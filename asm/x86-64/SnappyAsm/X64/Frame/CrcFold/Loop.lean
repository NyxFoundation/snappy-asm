import SnappyAsm.X64.Frame.CrcFold.Lanes
import SnappyAsm.X64.Frame.Crc.LoopSteps

/-! # The folding loop

`Inv n` says that the first `n` bytes are consumed: the pointers stand after them, they have been
copied when copying, and the eight lanes together hold their register. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

theorem laneReg_ne : ∀ i < 8, laneReg i ≠ .mm8 ∧ laneReg i ≠ .mm9 := by decide

theorem laneReg_inj : ∀ i < 8, ∀ j < 8, laneReg i = laneReg j → i = j := by decide

/-- The registers a caller may lose, cleared; RDI, RSP and the callee-saved ones stay. -/
def scratch (g : Reg64s) : Reg64s :=
  { g with rax := 0, rcx := 0, rdx := 0, rsi := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0 }

structure Kept (t s : MachineData) : Prop where
  regs : scratch t.regs = scratch s.regs
  df : t.df = s.df

theorem Kept.trans {u t s : MachineData} (h : Kept u t) (g : Kept t s) : Kept u s :=
  ⟨h.regs.trans g.regs, h.df.trans g.df⟩

theorem Kept.field {t s : MachineData} (h : Kept t s) {α : Type} (f : Reg64s → α) :
    f (scratch t.regs) = f (scratch s.regs) := congrArg f h.regs

theorem SameScalars.kept {t s : MachineData} (h : SameScalars t s) : Kept t s :=
  ⟨congrArg scratch h.regs, h.df⟩

/-- The pointers and the count after `n` of `size` bytes. -/
structure Cursor (copy : Bool) (g : Reg64s) (p q : BitVec 64) (size n : Nat) : Prop where
  input : g.rsi.toBitVec = p + .ofNat 64 n
  output : copy = true → g.rdx.toBitVec = q + .ofNat 64 n
  remaining : g.r11.toBitVec = .ofNat 64 (size - n)

def laneValues (z : RegZmms) (i : Nat) : BitVec 128 := getX z (laneReg i)

def k128 : BitVec 128 := 0x7417153f00000000#64 ++ 0x6577b24500000000#64

structure Inv (copy : Bool) (s : MachineData) (B O : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (c : BitVec 32) (n : Nat) : Prop where
  cursor : Cursor copy s.regs p q B.length n
  memory : s.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O n) q R
  constant : getX s.zmms .mm8 = k128
  crc : lanesCrc (laneValues s.zmms) 8 = crcBytes c (B.take n)

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

def stepLength (copy : Bool) : Nat := if copy then 7 else 6

/-- Lane `lane` folded and the next input added. -/
theorem step_exec (copy : Bool) (lane : Nat) (hlane : lane < 8) (i : Nat)
    (code : Here P i (stepLane copy lane))
    (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop) (n : Nat)
    (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64) (room : n + 128 ≤ B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O (n + 16 * lane)) q R)
    (cursor : Cursor copy s.regs p q B.length n) (hk : getX s.zmms .mm8 = k128) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + stepLength copy) ∧ SameScalars st.data s ∧
        (∀ r, r ≠ .mm9 → r ≠ laneReg lane → getX st.data.zmms r = getX s.zmms r) ∧
        getX st.data.zmms (laneReg lane) =
          fold 0x6577b24500000000#64 0x7417153f00000000#64 (getX s.zmms (laneReg lane)) ^^^
            laneAt (B.drop n) lane ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O (n + 16 * (lane + 1))) q R))
      ⟨s, (exe).addrOf i⟩ := by
  obtain ⟨h8, h9⟩ := laneReg_ne lane hlane
  refine eventually_trans _ _ _ _ (fold_exec _ h8 h9 code.left.left s _ _ hk) ?_
  rintro ⟨t, pc⟩ ⟨rfl, ht, mem, others, folded⟩
  dsimp only at ht mem others folded
  refine eventually_trans _ _ _ _ (next_exec copy lane hlane (i := i + 4) code.left.right t B O p q R n
    hO hB (by omega) (mem ▸ hm) (by rw [ht.regs]; exact cursor.input)
    (fun h => by rw [ht.regs]; exact cursor.output h)) ?_
  rintro ⟨u, pc⟩ ⟨rfl, hu, keep, loaded, mem'⟩
  dsimp only at hu keep loaded mem'
  have last := code.right.head
  refine pxor_step (r := laneReg lane) (a := .mm9) (by
    rw [show i + 4 + (nextCode copy lane).length =
      i + (foldCode (laneReg lane) ++ nextCode copy lane).length by simp [foldCode]; omega]
    exact last) ?_
  refine Eventually.done _ ⟨?_, ⟨hu.regs.trans ht.regs, hu.df.trans ht.df⟩, ?_, ?_, mem'⟩
  · apply congrArg (exe).addrOf
    cases copy <;> simp [nextCode, stepLength]
  · intro r hr hl
    dsimp only
    rw [getX_setX_ne _ _ hl, keep r hr, others r hr hl]
  · dsimp only
    rw [getX_setX_self, keep _ h9, folded, loaded]

/-- The first `j` lanes of one round of the loop. -/
theorem steps_exec (copy : Bool) (i : Nat)
    (code : ∀ j < 8, Here P (i + stepLength copy * j) (stepLane copy j))
    (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop) (n : Nat)
    (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64) (room : n + 128 ≤ B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O n) q R)
    (cursor : Cursor copy s.regs p q B.length n) (hk : getX s.zmms .mm8 = k128)
    (j : Nat) (hj : j ≤ 8) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + stepLength copy * j) ∧ SameScalars st.data s ∧
        getX st.data.zmms .mm8 = k128 ∧
        (∀ l < j, laneValues st.data.zmms l =
          fold 0x6577b24500000000#64 0x7417153f00000000#64 (laneValues s.zmms l) ^^^
            laneAt (B.drop n) l) ∧
        (∀ l < 8, j ≤ l → laneValues st.data.zmms l = laneValues s.zmms l) ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O (n + 16 * j)) q R))
      ⟨s, (exe).addrOf i⟩ := by
  induction j with
  | zero =>
    exact Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, hk, fun l hl => absurd hl (Nat.not_lt_zero l),
      fun _ _ _ => rfl, hm⟩
  | succ j ih =>
    refine eventually_trans _ _ _ _ (ih (by omega)) ?_
    rintro ⟨t, pc⟩ ⟨rfl, ht, constant, done, rest, mem⟩
    dsimp only at ht constant done rest mem
    refine eventually_weaken _ _ _ _ ?_ (step_exec copy j (by omega) _ (code j (by omega)) t B O p q
      R n hO hB room mem ⟨by rw [ht.regs]; exact cursor.input,
        fun h => by rw [ht.regs]; exact cursor.output h, by rw [ht.regs]; exact cursor.remaining⟩
      constant)
    rintro st ⟨hpc, hst, others, value, mem'⟩
    refine ⟨hpc.trans (congrArg (exe).addrOf (by rw [Nat.mul_succ]; omega)), hst.trans ht, ?_, ?_, ?_, mem'⟩
    · rw [others _ (by decide) (Ne.symm (laneReg_ne j (by omega)).1), constant]
    · intro l hl
      by_cases e : l = j
      · subst e
        rw [laneValues, value]
        exact congrArg (fun x => fold _ _ x ^^^ _) (rest l (by omega) (Nat.le_refl l))
      · rw [laneValues, others _ (laneReg_ne l (by omega)).2
          (fun h => e (laneReg_inj l (by omega) j (by omega) h))]
        exact done l (by omega)
    · intro l hl hjl
      rw [laneValues, others _ (laneReg_ne l hl).2
        (fun h => absurd (laneReg_inj l hl j (by omega) h) (by omega))]
      exact rest l hl (by omega)

def advanceLength (copy : Bool) : Nat := if copy then 4 else 3

theorem advance_exec (copy : Bool) (i : Nat) (code : Here P i (advance copy)) (s : MachineData)
    (p q : BitVec 64) (size n : Nat) (cursor : Cursor copy s.regs p q size n)
    (hsize : size < 2 ^ 64) (room : n + 128 ≤ size) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + advanceLength copy) ∧ Kept st.data s ∧
        st.data.zmms = s.zmms ∧ st.data.dmem = s.dmem ∧ st.data.regs.r10 = s.regs.r10 ∧
        Cursor copy st.data.regs p q size (n + 128) ∧
        st.data.status.cf = decide (size - (n + 128) < 128)) ⟨s, (exe).addrOf i⟩ := by
  have next : BitVec.ofNat 64 n + 128#64 = .ofNat 64 (n + 128) := (BitVec.ofNat_add _ _).symm
  have count : s.regs.r11.toBitVec - 128#64 = .ofNat 64 (size - (n + 128)) := by
    rw [cursor.remaining, show 128#64 = BitVec.ofNat 64 128 from rfl,
      Crc.count_sub _ _ (by omega)]
    congr 1
  have small : (BitVec.ofNat 64 (size - (n + 128))).toNat = size - (n + 128) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases copy with
  | false =>
    refine add_const_step code.head (w := p + .ofNat 64 (n + 128)) ?_ ?_
    · change s.regs.rsi.toBitVec + 128#64 = _
      rw [cursor.input, BitVec.add_assoc, next]
    intro f1
    refine sub_const_step code.tail.head ?_
    intro f2
    refine cmp_const_step code.tail.tail.head (w := .ofNat 64 (size - (n + 128))) count rfl ?_
    intro f3 _ hcf
    refine Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, nofun, count⟩, ?_⟩
    rw [small] at hcf
    exact hcf
  | true =>
    refine add_const_step code.head (w := p + .ofNat 64 (n + 128)) ?_ ?_
    · change s.regs.rsi.toBitVec + 128#64 = _
      rw [cursor.input, BitVec.add_assoc, next]
    intro f1
    refine add_const_step code.tail.head (w := q + .ofNat 64 (n + 128)) ?_ ?_
    · change s.regs.rdx.toBitVec + 128#64 = _
      rw [cursor.output rfl, BitVec.add_assoc, next]
    intro f1
    refine sub_const_step code.tail.tail.head ?_
    intro f2
    refine cmp_const_step code.tail.tail.tail.head (w := .ofNat 64 (size - (n + 128))) count rfl ?_
    intro f3 _ hcf
    refine Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, fun _ => rfl, count⟩, ?_⟩
    rw [small] at hcf
    exact hcf

end
end SnappyAsm.X64.Frame.CrcFold
