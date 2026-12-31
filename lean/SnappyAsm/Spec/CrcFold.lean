module

public import SnappyAsm.Spec.CrcWords
public import Kraken.X64.SIMD

/-! # CRC-32C by carry-less folding

`laneCrc x` is the CRC register after the sixteen bytes of the lane `x`, starting from zero. A fold
multiplies the two quadwords of a lane by two constants and adds the products. The facts here say
that it does to `laneCrc` what a number of zero bytes would do to the register.

Everything is additive over exclusive or, so an equation between two such maps holds for all lanes
once it holds for the 128 lanes with a single bit set, which the kernel checks. -/

@[expose] public section
namespace SnappyAsm.Spec

/-- The register after the sixteen little-endian bytes of `x`, from a zero register. -/
def laneCrc (x : BitVec 128) : BitVec 32 :=
  slicing16 0#32 (x.extractLsb' 0 64) (x.extractLsb' 64 64)

/-- What `movdqa`, two `pclmulqdq` and `pxor` compute from a lane and a constant pair. -/
def fold (low high : BitVec 64) (x : BitVec 128) : BitVec 128 :=
  BitVec.clmul (x.extractLsb' 0 64) low ^^^ BitVec.clmul (x.extractLsb' 64 64) high

/-! ## Additive maps -/

def Additive {m n : Nat} (f : BitVec m → BitVec n) : Prop :=
  ∀ x y, f (x ^^^ y) = f x ^^^ f y

theorem Additive.zero {m n : Nat} {f : BitVec m → BitVec n} (hf : Additive f) : f 0#m = 0#n := by
  have h := hf 0#m 0#m
  simpa using h

theorem Additive.comp {l m n : Nat} {g : BitVec m → BitVec n} {f : BitVec l → BitVec m}
    (hg : Additive g) (hf : Additive f) : Additive fun x => g (f x) := by
  intro x y
  simp only [hf x y, hg (f x) (f y)]

theorem Additive.xor {m n : Nat} {f g : BitVec m → BitVec n} (hf : Additive f) (hg : Additive g) :
    Additive fun x => f x ^^^ g x := by
  intro x y
  simp only [hf x y, hg x y]
  ac_rfl

/-- Two additive maps that agree on single bits agree everywhere. -/
theorem Additive.ext {m n : Nat} {f g : BitVec m → BitVec n} (hf : Additive f) (hg : Additive g)
    (h : ∀ i < m, f (1#m <<< i) = g (1#m <<< i)) (x : BitVec m) : f x = g x := by
  have key : ∀ k, k ≤ m → f ((x.setWidth k).setWidth m) = g ((x.setWidth k).setWidth m) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show x.setWidth 0 = 0#0 from Subsingleton.elim _ _]
      simp [hf.zero, hg.zero]
    | succ k ih =>
      intro hk
      have split : (x.setWidth (k + 1)).setWidth m =
          (x.setWidth k).setWidth m ^^^ (if x.getLsbD k then 1#m <<< k else 0#m) := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have one : (1#m <<< k).getLsbD i = decide (i = k) := by
          simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
          by_cases e : i = k <;> simp [e, hi] <;> omega
        rw [BitVec.getLsbD_xor, apply_ite (BitVec.getLsbD · i), one]
        simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
        rcases Nat.lt_trichotomy i k with l | rfl | l
        · simp [l, show i < k + 1 by omega, show i ≠ k by omega]
        · cases x.getLsbD i <;> simp
        · simp [show ¬ i < k by omega, show ¬ i < k + 1 by omega, show i ≠ k by omega]
      rw [split, hf, hg, ih (by omega)]
      split
      · rw [h k (by omega)]
      · rw [hf.zero, hg.zero]
  simpa using key m (Nat.le_refl m)

private theorem clmul_foldl (a c b : BitVec 64) (l : List Nat) (u v : BitVec 128) :
    l.foldl (fun acc i => if b.getLsbD i then acc ^^^ ((a ^^^ c).setWidth 128 <<< i) else acc)
        (u ^^^ v) =
      l.foldl (fun acc i => if b.getLsbD i then acc ^^^ (a.setWidth 128 <<< i) else acc) u ^^^
      l.foldl (fun acc i => if b.getLsbD i then acc ^^^ (c.setWidth 128 <<< i) else acc) v := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    by_cases h : b.getLsbD i
    · simp only [h, ite_true]
      rw [← ih]
      congr 1
      rw [BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]
      ac_rfl
    · simp only [h]
      exact ih u v

theorem clmul_additive (b : BitVec 64) : Additive fun a => BitVec.clmul a b := by
  intro a c
  have h := clmul_foldl a c b (List.range 64) 0#128 0#128
  simpa [BitVec.clmul] using h

theorem extract_additive {n : Nat} (start length : Nat) :
    Additive fun x : BitVec n => x.extractLsb' start length :=
  fun _ _ => BitVec.extractLsb'_xor

theorem fold_additive (low high : BitVec 64) : Additive (fold low high) :=
  ((clmul_additive low).comp (extract_additive 0 64)).xor
    ((clmul_additive high).comp (extract_additive 64 64))

theorem laneCrc_additive : Additive laneCrc := by
  intro x y
  simp only [laneCrc, slicing16, BitVec.extractLsb'_xor, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_zero, BitVec.xor_zero, wordSlice_xor]
  ac_rfl

theorem crcBits_additive (n : Nat) : Additive (crcBits n) := crcBits_xor n

/-! ## The constants of the program -/

set_option maxRecDepth 100000 in
/-- One step of the main loop moves a lane 128 bytes forward. -/
theorem fold_128 (x : BitVec 128) :
    laneCrc (fold 0x6577b24500000000#64 0x7417153f00000000#64 x) =
      crcBits (8 * 128) (laneCrc x) :=
  Additive.ext (laneCrc_additive.comp (fold_additive _ _))
    ((crcBits_additive _).comp laneCrc_additive) (by decide +kernel) x

set_option maxRecDepth 100000 in
/-- One step of the join moves a lane 16 bytes forward. -/
theorem fold_16 (x : BitVec 128) :
    laneCrc (fold 0x3743f7bd00000000#64 0x3171d43000000000#64 x) =
      crcBits (8 * 16) (laneCrc x) :=
  Additive.ext (laneCrc_additive.comp (fold_additive _ _))
    ((crcBits_additive _).comp laneCrc_additive) (by decide +kernel) x

/-- The last sixteen bytes to the register: folds to 96 and then to 64 bits, and the Barrett
quotient and product with their low halves cut to 32 bits. -/
def reduce (x : BitVec 128) : BitVec 32 :=
  let a := fold 0x493c7d2700000000#64 0x100000000#64 x
  let b := BitVec.clmul (a.extractLsb' 0 64) 0xdd45aab800000000#64 ^^^ a
  let c := b.extractLsb' 64 64
  let quotient := BitVec.clmul ((c.setWidth 32).setWidth 64) 0xdea713f1#64
  let product := BitVec.clmul ((quotient.setWidth 32).setWidth 64) 0x105ec76f1#64
  (c ^^^ product.setWidth 64).extractLsb' 32 32

theorem setWidth_additive (m n : Nat) : Additive fun x : BitVec m => x.setWidth n :=
  fun _ _ => BitVec.setWidth_xor

theorem reduce_additive : Additive reduce := by
  have a := fold_additive 0x493c7d2700000000#64 0x100000000#64
  have b := ((clmul_additive 0xdd45aab800000000#64).comp ((extract_additive 0 64).comp a)).xor a
  have c := (extract_additive 64 64).comp b
  have cut {n : Nat} : Additive fun x : BitVec n => (x.setWidth 32).setWidth 64 :=
    (setWidth_additive 32 64).comp (setWidth_additive n 32)
  have quotient := (clmul_additive 0xdea713f1#64).comp (cut.comp c)
  have product := (clmul_additive 0x105ec76f1#64).comp (cut.comp quotient)
  exact (extract_additive 32 32).comp (c.xor ((setWidth_additive 128 64).comp product))

set_option maxRecDepth 100000 in
theorem reduce_eq (x : BitVec 128) : reduce x = laneCrc x :=
  Additive.ext reduce_additive laneCrc_additive (by decide +kernel) x

end SnappyAsm.Spec
