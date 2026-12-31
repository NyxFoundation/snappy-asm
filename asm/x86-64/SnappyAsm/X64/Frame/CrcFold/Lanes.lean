import SnappyAsm.X64.Frame.CrcFold.VectorSteps

/-! # One lane at a time

The rules here are about a piece of code at any place of any program (`Here`), so that the same
rule serves every lane and both programs. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

/-- The piece `code` starts at index `i` of `P`. -/
def Here (P : Program) (i : Nat) (code : Program) : Prop :=
  ∀ j, j < code.length → P[i + j]? = code[j]?

theorem Here.left {P : Program} {i : Nat} {a b : Program} (h : Here P i (a ++ b)) : Here P i a := by
  intro j hj
  rw [h j (by simp; omega), List.getElem?_append_left hj]

theorem Here.right {P : Program} {i : Nat} {a b : Program} (h : Here P i (a ++ b)) :
    Here P (i + a.length) b := by
  intro j hj
  rw [Nat.add_assoc, h (a.length + j) (by simp; omega), List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem Here.head {P : Program} {i : Nat} {d : Directive} {code : Program}
    (h : Here P i (d :: code)) : P[i]? = some d := h 0 (by simp)

theorem Here.tail {P : Program} {i : Nat} {d : Directive} {code : Program}
    (h : Here P i (d :: code)) : Here P (i + 1) code := by
  intro j hj
  have := h (j + 1) (by simp; omega)
  rw [show i + 1 + j = i + (j + 1) by omega, this]
  rfl

/-- Everything but the vector registers, the flags and the memory is the same. -/
structure SameScalars (t s : MachineData) : Prop where
  regs : t.regs = s.regs
  df : t.df = s.df

theorem SameScalars.trans {u t s : MachineData} (h : SameScalars u t) (g : SameScalars t s) :
    SameScalars u s := ⟨h.regs.trans g.regs, h.df.trans g.df⟩

/-- When copying, the output bytes `O` at `q`, and otherwise nothing, next to `R`. -/
def Output (copy : Bool) (O : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if copy then Eq (O.At q) ⋆ R else R

/-- The output after `n` bytes of `B` have been copied over it. -/
def copied (B O : List UInt8) (n : Nat) : List UInt8 := B.take n ++ O.drop n

theorem copied_length (B O : List UInt8) (n : Nat) (h : O.length = B.length) (hn : n ≤ B.length) :
    (copied B O n).length = B.length := by
  simp [copied]; omega

theorem copied_next (B O : List UInt8) (n k : Nat) (h : O.length = B.length)
    (hn : n + k ≤ B.length) :
    Block.replaceSlice (copied B O n) ((B.drop n).take k) n = copied B O (n + k) := by
  have hl : (B.take n).length = n := by simp; omega
  have hk : ((B.drop n).take k).length = k := by simp; omega
  simp only [Block.replaceSlice, copied, hk]
  have hd : (B.take n).drop (n + k) = [] := List.drop_eq_nil_of_le (by rw [hl]; omega)
  rw [List.take_left' hl, List.drop_append, hd, hl, List.nil_append, List.drop_drop,
    show n + (n + k - n) = n + k by omega, List.take_add, List.append_assoc]

section
variable {P : Program} [WellFormedLayout P] {i : Nat}
local notation "exe" => Kraken.Program.toExecutable P

/-- The next lane of input is in XMM9, and in the output when copying. -/
theorem next_exec (copy : Bool) (lane : Nat) (hlane : lane < 8) (code : Here P i (nextCode copy lane))
    (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop) (n : Nat)
    (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (room : n + 16 * lane + 16 ≤ B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O (n + 16 * lane)) q R)
    (hsi : s.regs.rsi.toBitVec = p + .ofNat 64 n)
    (hdx : copy = true → s.regs.rdx.toBitVec = q + .ofNat 64 n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + (nextCode copy lane).length) ∧ SameScalars st.data s ∧
        (∀ r, r ≠ .mm9 → getX st.data.zmms r = getX s.zmms r) ∧
        getX st.data.zmms .mm9 = laneAt (B.drop n) lane ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O (n + 16 * (lane + 1))) q R))
      ⟨s, (exe).addrOf i⟩ := by
  have offset : ((Int64.ofNat (16 * lane)).toBitVec : BitVec 64) = .ofNat 64 (16 * lane) := rfl
  have value : BitVec.ofInt 128 (Int.ofBytes ((B.drop (n + 16 * lane)).take 16)) =
      laneAt (B.drop n) lane := by rw [laneAt, List.drop_drop]
  refine load_step (n + 16 * lane) code.head hm room (by omega) ?_ value ?_
  · change s.regs.rsi.toBitVec + _ = _
    rw [hsi, offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  cases copy with
  | false =>
    refine Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, fun r hr => getX_setX_ne _ _ hr,
      getX_setX_self _ _ _, ?_⟩
    exact hm
  | true =>
    have hO := hO rfl
    have length := copied_length B O (n + 16 * lane) hO (by omega)
    have hm' := hm
    rw [Output, ite_eq_left rfl, sep_comm_l] at hm'
    refine store_step (n + 16 * lane) ((B.drop (n + 16 * lane)).take 16) code.tail.head hm'
      (by rw [length]; exact room) (by rw [length]; omega) (by simp; omega) ?_ ?_ ?_
    · change s.regs.rdx.toBitVec + _ = _
      rw [hdx rfl, offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact (getX_setX_self _ _ _).trans value.symm
    intro m hm2
    refine Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, fun r hr => getX_setX_ne _ _ hr,
      getX_setX_self _ _ _, ?_⟩
    rw [copied_next B O (n + 16 * lane) 16 hO (by omega), sep_comm_l] at hm2
    exact hm2

/-- A lane moves forward by the constants in XMM8. -/
theorem fold_exec (r : RegMm) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (code : Here P i (foldCode r))
    (s : MachineData) (low high : BitVec 64) (hk : getX s.zmms .mm8 = high ++ low) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 4) ∧ SameScalars st.data s ∧ st.data.dmem = s.dmem ∧
        (∀ a, a ≠ .mm9 → a ≠ r → getX st.data.zmms a = getX s.zmms a) ∧
        getX st.data.zmms r = fold low high (getX s.zmms r))
      ⟨s, (exe).addrOf i⟩ := by
  have kl : (high ++ low).extractLsb' 0 64 = low := BitVec.extractLsb'_append_eq_right
  have kh : (high ++ low).extractLsb' 64 64 = high := BitVec.extractLsb'_append_eq_left
  have h98 : RegMm.mm8 ≠ .mm9 := by decide
  refine movdqa_step code.head ?_
  refine pclmul_step code.tail.head (v := BitVec.clmul ((getX s.zmms r).extractLsb' 0 64) low) ?_ ?_
  · dsimp only
    rw [getX_setX_ne _ _ h9, getX_setX_ne _ _ h98, hk, clmulQwords_eq]
    simp only [kl]
    rfl
  refine pclmul_step code.tail.tail.head
    (v := BitVec.clmul ((getX s.zmms r).extractLsb' 64 64) high) ?_ ?_
  · dsimp only
    rw [getX_setX_ne _ _ (Ne.symm h9), getX_setX_self, getX_setX_ne _ _ (Ne.symm h8),
      getX_setX_ne _ _ h98, hk, clmulQwords_eq]
    simp only [kh]
    rfl
  refine pxor_step code.tail.tail.tail.head ?_
  refine Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
  · intro a ha har
    dsimp only
    rw [getX_setX_ne _ _ har, getX_setX_ne _ _ ha, getX_setX_ne _ _ har, getX_setX_ne _ _ ha]
  · dsimp only
    rw [getX_setX_self, getX_setX_self, getX_setX_ne _ _ h9, getX_setX_self]
    rfl

end
end SnappyAsm.X64.Frame.CrcFold
