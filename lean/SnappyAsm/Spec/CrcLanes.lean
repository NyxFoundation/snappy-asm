module

public import SnappyAsm.Spec.CrcFold

/-! # Eight lanes at once

The register after consecutive lanes, and what the start, a step and the join of the folding
program do to it. -/

@[expose] public section
namespace SnappyAsm.Spec

/-- The register after the lanes `x 0 … x (n - 1)` in order, from a zero register. -/
def lanesCrc (x : Nat → BitVec 128) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => crcBits (8 * 16) (lanesCrc x n) ^^^ laneCrc (x n)

theorem lanesCrc_xor (x y : Nat → BitVec 128) (n : Nat) :
    lanesCrc (fun i => x i ^^^ y i) n = lanesCrc x n ^^^ lanesCrc y n := by
  induction n with
  | zero => simp [lanesCrc]
  | succ n ih =>
    simp only [lanesCrc, ih, crcBits_xor, laneCrc_additive (x n) (y n)]
    ac_rfl

theorem crcBits_comm (m n : Nat) (c : BitVec 32) :
    crcBits m (crcBits n c) = crcBits n (crcBits m c) := by
  rw [← crcBits_add, ← crcBits_add, Nat.add_comm]

theorem lanesCrc_fold (x : Nat → BitVec 128) (n : Nat) :
    lanesCrc (fun i => fold 0x6577b24500000000#64 0x7417153f00000000#64 (x i)) n =
      crcBits (8 * 128) (lanesCrc x n) := by
  induction n with
  | zero => simp [lanesCrc, crcBits_zero]
  | succ n ih => simp only [lanesCrc, ih, fold_128, crcBits_xor, crcBits_comm (8 * 16)]

theorem lanesCrc_congr {x y : Nat → BitVec 128} {n : Nat} (h : ∀ i < n, x i = y i) :
    lanesCrc x n = lanesCrc y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lanesCrc, lanesCrc, ih fun i hi => h i (by omega), h n (by omega)]

/-- Lane `i` of the bytes `B`, as `movdqu` loads it. -/
def laneAt (B : List UInt8) (i : Nat) : BitVec 128 :=
  BitVec.ofInt 128 (Int.ofBytes ((B.drop (16 * i)).take 16))

theorem word_of_bytes (w : BitVec 64) (bytes : List UInt8) (h : bytes.length = 8)
    (hw : w.toNat = Nat.ofBytes bytes) : wordBytes w = bytes := by
  rw [wordBytes, hw, Nat.toBytes_ofBytes 8 bytes (by omega), List.take_of_length_le (by omega)]

theorem lane_words (bytes : List UInt8) (h : bytes.length = 16) :
    let x := BitVec.ofInt 128 (Int.ofBytes bytes)
    wordBytes (x.extractLsb' 0 64) ++ wordBytes (x.extractLsb' 64 64) = bytes := by
  have bound (l : List UInt8) (n : Nat) (hl : l.length = n) : Nat.ofBytes l < 256 ^ n := by
    have := Int.ofBytes_lt l
    rw [int_ofBytes_nat, hl] at this
    apply Int.ofNat_lt.mp
    rw [Int.natCast_pow]
    exact this
  have la : (bytes.take 8).length = 8 := by simp; omega
  have lb : (bytes.drop 8).length = 8 := by simp; omega
  have ha := bound _ 8 la
  have hb := bound _ 8 lb
  have split : Nat.ofBytes bytes = Nat.ofBytes (bytes.take 8) + 256 ^ 8 * Nat.ofBytes (bytes.drop 8) := by
    have := Int.ofBytes_append (bytes.take 8) (bytes.drop 8)
    rw [List.take_append_drop, int_ofBytes_nat, int_ofBytes_nat, int_ofBytes_nat, la] at this
    apply Int.ofNat_inj.mp
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    exact this
  have value : (BitVec.ofInt 128 (Int.ofBytes bytes)).toNat = Nat.ofBytes bytes := by
    rw [int_ofBytes_nat, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact bound _ 16 h
  intro x
  rw [word_of_bytes (x.extractLsb' 0 64) (bytes.take 8) la, word_of_bytes (x.extractLsb' 64 64) (bytes.drop 8) lb,
    List.take_append_drop]
  · rw [BitVec.extractLsb'_toNat, value, split, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.extractLsb'_toNat, value, split, Nat.shiftRight_eq_div_pow]
    omega

theorem laneCrc_bytes (bytes : List UInt8) (h : bytes.length = 16) :
    laneCrc (BitVec.ofInt 128 (Int.ofBytes bytes)) = crcBytes 0#32 bytes := by
  rw [laneCrc, slicing16_correct, lane_words bytes h]

/-- The lanes loaded from `B` hold the register after its first `16 n` bytes. -/
theorem lanesCrc_bytes (B : List UInt8) (n : Nat) (h : 16 * n ≤ B.length) :
    lanesCrc (laneAt B) n = crcBytes 0#32 (B.take (16 * n)) := by
  induction n with
  | zero => simp [lanesCrc, crcBytes]
  | succ n ih =>
    have length : ((B.drop (16 * n)).take 16).length = 16 := by simp; omega
    rw [lanesCrc, ih (by omega), laneAt, laneCrc_bytes _ length,
      show 16 * (n + 1) = 16 * n + 16 by omega, List.take_add, crcBytes_append,
      crcBytes_form (crcBytes 0#32 (B.take (16 * n))), crcBytes_form 0#32 ((B.drop _).take 16),
      length, crcBits_zero, BitVec.zero_xor]

theorem laneCrc_seed (c : BitVec 32) (x : BitVec 128) :
    laneCrc (x ^^^ c.setWidth 128) = laneCrc x ^^^ crcBits (8 * 16) c := by
  rw [laneCrc_additive]
  congr 1
  exact Additive.ext (f := fun c : BitVec 32 => laneCrc (c.setWidth 128))
    (laneCrc_additive.comp (setWidth_additive 32 128)) (crcBits_additive _) (by decide +kernel) c

/-- Adding a register to the first lane continues it over all the lanes. -/
theorem lanesCrc_seed (c : BitVec 32) (n : Nat) :
    lanesCrc (fun i => if i = 0 then c.setWidth 128 else 0#128) (n + 1) =
      crcBits (8 * (16 * (n + 1))) c := by
  induction n with
  | zero =>
    have h := laneCrc_seed c 0#128
    rw [BitVec.zero_xor, laneCrc_additive.zero, BitVec.zero_xor] at h
    simp only [lanesCrc, crcBits_zero, BitVec.zero_xor, ite_true, h]
  | succ n ih =>
    rw [lanesCrc, ih, ← crcBits_add]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, laneCrc_additive.zero,
      BitVec.xor_zero]
    congr 1

theorem lanes_start (c : BitVec 32) (B : List UInt8) (h : 128 ≤ B.length) :
    lanesCrc (fun i => laneAt B i ^^^ if i = 0 then c.setWidth 128 else 0#128) 8 =
      crcBytes c (B.take 128) := by
  have length : (B.take 128).length = 128 := by simp; omega
  rw [lanesCrc_xor, lanesCrc_seed c 7, lanesCrc_bytes B 8 (by omega), crcBytes_form c,
    crcBytes_form 0#32, length, crcBits_zero, BitVec.zero_xor, BitVec.xor_comm]

/-- Folding one lane into the next. -/
theorem lanes_join (x : Nat → BitVec 128) (y : BitVec 128) (n : Nat)
    (h : laneCrc y = lanesCrc x n) :
    laneCrc (fold 0x3743f7bd00000000#64 0x3171d43000000000#64 y ^^^ x n) = lanesCrc x (n + 1) := by
  rw [laneCrc_additive, fold_16, h, lanesCrc]

/-- A step of the main loop: fold every lane and add the next 128 bytes. -/
theorem lanes_step (x : Nat → BitVec 128) (B : List UInt8) (h : 128 ≤ B.length) :
    lanesCrc (fun i => fold 0x6577b24500000000#64 0x7417153f00000000#64 (x i) ^^^ laneAt B i) 8 =
      crcBytes (lanesCrc x 8) (B.take 128) := by
  have length : (B.take 128).length = 128 := by simp; omega
  rw [lanesCrc_xor, lanesCrc_fold, lanesCrc_bytes B 8 (by omega), crcBytes_form (lanesCrc x 8),
    crcBytes_form 0#32, length, crcBits_zero, BitVec.zero_xor]

end SnappyAsm.Spec
