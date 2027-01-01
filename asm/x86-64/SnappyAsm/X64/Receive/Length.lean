import SnappyAsm.X64.Receive.Results
import SnappyAsm.X64.Frame.CrcFold.Part

/-! # One byte of the length -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive Std.ExtHashMap
open Frame

/-- The input first. -/
theorem Inside.input_first {e : Env} {t : MachineData} {H D O : List UInt8} (h : Inside e t H D O) :
    t.dmem =⋆ Eq (e.bytes.At e.input) ⋆ (Eq (H.At e.context) ⋆ (Eq (D.At (e.context + 96#64)) ⋆
      (Eq (O.At e.output) ⋆ e.rest))) := by
  have hm := h.memory
  rw [sep_comm_l (Eq (D.At _)), sep_comm_l (Eq (H.At _))] at hm
  exact hm

section
variable {H : List UInt8} {s : State} (size : H.length = 96) (fields : Fields H s)
include size fields

theorem Fields.set_declared (n : Nat) :
    Fields (setQword H 2 (.ofNat 64 n)) { s with declared := n } := by
  have l : 8 * 2 + 8 ≤ H.length := by omega
  constructor <;> first
    | exact qwordAt_setQword_self _ l
    | (rw [qwordAt_setQword_ne _ l (by decide)]
       first | exact fields.cap | exact fields.index | exact fields.produced | exact fields.total | exact fields.kind)

theorem Fields.set_index (n : Nat) : Fields (setQword H 3 (.ofNat 64 n)) { s with index := n } := by
  have l : 8 * 3 + 8 ≤ H.length := by omega
  constructor <;> first
    | exact qwordAt_setQword_self _ l
    | (rw [qwordAt_setQword_ne _ l (by decide)]
       first | exact fields.cap | exact fields.declared | exact fields.produced | exact fields.total | exact fields.kind)

theorem Fields.set_produced (n : Nat) : Fields (setQword H 4 (.ofNat 64 n)) { s with produced := n } := by
  have l : 8 * 4 + 8 ≤ H.length := by omega
  constructor <;> first
    | exact qwordAt_setQword_self _ l
    | (rw [qwordAt_setQword_ne _ l (by decide)]
       first | exact fields.cap | exact fields.declared | exact fields.index | exact fields.total | exact fields.kind)

theorem Fields.set_total (n : Nat) : Fields (setQword H 5 (.ofNat 64 n)) { s with total := n } := by
  have l : 8 * 5 + 8 ≤ H.length := by omega
  constructor <;> first
    | exact qwordAt_setQword_self _ l
    | (rw [qwordAt_setQword_ne _ l (by decide)]
       first | exact fields.cap | exact fields.declared | exact fields.index | exact fields.produced | exact fields.kind)

theorem Fields.set_kind (n : Nat) : Fields (setQword H 6 (.ofNat 64 n)) { s with kind := n } := by
  have l : 8 * 6 + 8 ≤ H.length := by omega
  constructor <;> first
    | exact qwordAt_setQword_self _ l
    | (rw [qwordAt_setQword_ne _ l (by decide)]
       first | exact fields.cap | exact fields.declared | exact fields.index | exact fields.produced | exact fields.total)
end

theorem toNat_small (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem shift_by_seven (i : Nat) (h : i ≤ 9) :
    BitVec.ofNat 64 i <<< 3 - .ofNat 64 i = .ofNat 64 (7 * i) ∧
      (((BitVec.ofNat 64 (7 * i)).take 8).toNat &&& 63) = 7 * i := by
  have key : ∀ i : Fin 10, BitVec.ofNat 64 i.val <<< 3 - .ofNat 64 i.val = .ofNat 64 (7 * i.val) ∧
      (((BitVec.ofNat 64 (7 * i.val)).take 8).toNat &&& 63) = 7 * i.val := by decide
  exact key ⟨i, by omega⟩

theorem low_seven (b : UInt8) : BitVec.ofNat 64 b.toNat &&& 127#64 = .ofNat 64 (b.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  have := b.toNat_lt
  rw [BitVec.toNat_and, toNat_small _ (by omega), toNat_small 127 (by decide), toNat_small _ (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7

theorem shifted_number (n k : Nat) : BitVec.ofNat 64 n <<< (7 * k) = .ofNat 64 (n * 128 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show 128 ^ k = 2 ^ (7 * k) by rw [Nat.pow_mul], Nat.mod_mul_mod]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

set_option maxHeartbeats 2000000 in
theorem length_exec (e : Env) (s : State) (O : List UInt8) (t : MachineData) (H D : List UInt8)
    (valid : Valid s e.bytes.length) (phase : s.phase = .length) (inside : Inside e t H D O)
    (fields : Fields H s) (rsi : t.regs.rsi.toBitVec = e.input) :
    Eventually (step1 exe) (Answered e s O (step s e.bytes O.length)) ⟨t, (exe).addrOf 8⟩ := by
  obtain ⟨cap, -, shape⟩ := valid
  rw [phase] at shape
  obtain ⟨one, nine, small, -, -⟩ := shape
  obtain ⟨b, hb⟩ : ∃ b, e.bytes = [b] := List.length_eq_one_iff.mp one
  have reply : step s e.bytes O.length = lengthStep s b.toNat := by
    unfold step; rw [phase, hb]
  rw [reply]
  have byte := b.toNat_lt
  have power : 128 ^ s.index ≤ 128 ^ 9 := Nat.pow_le_pow_right (by decide) nine
  have code := length_here
  refine load_byte_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) 0
    code.left.left.left.head inside.input_first (by omega) (by have := inside.size; omega)
    (by change t.regs.rsi.toBitVec + 0#64 = _; rw [rsi]) ?_
  rw [show e.bytes[0] = b by simp [hb]]
  refine state_load 3 (by decide) (inside.regs_changed (t.regs.set64 .rax _) t.status rfl)
    code.left.left.left.tail.head rfl fields.index ?_
  refine cmp_const_step code.left.left.left.tail.tail.head (w := .ofNat 64 s.index) rfl rfl ?_
  intro f hz _
  have rest (f : StatusFlags) (ok : ¬ (s.index = 9 ∧ 1 < b.toNat)) :
      Eventually (step1 exe) (Answered e s O (lengthStep s b.toNat))
        ⟨stateOf t ((t.regs.set64 .rax (.ofNat 64 b.toNat)).set64 .r8 (.ofNat 64 s.index)) f t.dmem,
          (exe).addrOf 14⟩ := by
    have code : Here program 14 (lengthCode.drop 6) := by
      have := length_here
      intro j hj
      rw [show 14 + j = 8 + (6 + j) by omega, this (6 + j) (by simp at hj; omega), List.getElem?_drop]
    have bound : s.declared + b.toNat % 128 * 128 ^ s.index < 2 ^ 64 := by
      have := Nat.mod_lt b.toNat (by decide : 0 < 128)
      by_cases last : s.index = 9
      · have : b.toNat ≤ 1 := by omega
        rw [last] at small ⊢
        have : b.toNat % 128 * 128 ^ 9 ≤ 1 * 128 ^ 9 := Nat.mul_le_mul_right _ (by omega)
        omega
      · have eight : 128 ^ s.index ≤ 128 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
        have : b.toNat % 128 * 128 ^ s.index ≤ 127 * 128 ^ s.index := Nat.mul_le_mul_right _ (by omega)
        omega
    refine label_step code.head ?_
    refine move_step code.tail.head (v := .ofNat 64 s.index) rfl ?_
    refine CrcFold.shl3_step code.tail.tail.head ?_
    intro f1
    refine sub_step code.tail.tail.tail.head (v := .ofNat 64 (7 * s.index))
      (shift_by_seven s.index nine).1 ?_
    intro f2
    refine move_step code.tail.tail.tail.tail.head (v := .ofNat 64 b.toNat) rfl ?_
    refine and_const_step code.tail.tail.tail.tail.tail.head ?_
    intro f3
    refine shl_cl_step (count := 7 * s.index) code.tail.tail.tail.tail.tail.tail.head ?_ (by omega) ?_
    · exact (shift_by_seven s.index nine).2
    intro f4
    refine state_load 2 (by decide) (inside.regs_changed _ _ ?_)
      code.tail.tail.tail.tail.tail.tail.tail.head rfl fields.declared ?_
    · rfl
    refine add_step code.tail.tail.tail.tail.tail.tail.tail.tail.head
      (v := .ofNat 64 (s.declared + b.toNat % 128 * 128 ^ s.index)) ?_ ?_
    · change (BitVec.ofNat 64 b.toNat &&& 127#64) <<< (7 * s.index) + BitVec.ofNat 64 s.declared = _
      rw [low_seven, shifted_number, ← BitVec.ofNat_add, Nat.add_comm]
    intro f5
    refine state_store 2 (by decide) (inside.regs_changed _ _ ?_)
      code.tail.tail.tail.tail.tail.tail.tail.tail.tail.head rfl rfl ?_
    · rfl
    intro m1 in1
    have fields1 := fields.set_declared inside.head (s.declared + b.toNat % 128 * 128 ^ s.index)
    refine cmp_const_step (m := m1) code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
      (w := .ofNat 64 b.toNat) rfl rfl ?_
    intro f6 _ hc
    rw [toNat_small _ (by omega)] at hc
    unfold lengthStep
    dsimp only
    rw [ite_eq_right ok]
    refine jae_step 35 code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head digits_label hc ?_ ?_
    · intro big
      change ¬ b.toNat < 128 at big
      rw [ite_eq_left (by omega)]
      have last : Here program 35 ([mark "digits", ins (.inc (.reg .r8)), store 24 .r8] ++ want 0 1) :=
        here_of (Here.of_eq (by decide +kernel)) (by decide)
      refine label_step last.left.head ?_
      refine inc_step last.left.tail.head (v := .ofNat 64 (s.index + 1)) (BitVec.ofNat_add _ _).symm ?_
      intro f7
      refine state_store 3 (by decide) (in1.regs_changed _ _ ?_) last.left.tail.tail.head rfl rfl ?_
      · rfl
      intro m2 in2
      have answer := want_exec e s { s with declared := s.declared + b.toNat % 128 * 128 ^ s.index, index := s.index + 1 }
        O [] .length 1 0 1 rfl rfl 38 last.right _ _ _ _ in2
        (fields1.set_index in1.head (s.index + 1)) (Untouched.refl _ _) (written_empty _ _)
      rw [show ({ s with phase := .length, declared := s.declared + b.toNat % 128 * 128 ^ s.index, index := s.index + 1 } : State) =
        { s with declared := s.declared + b.toNat % 128 * 128 ^ s.index, index := s.index + 1 } by rw [← phase]] at answer
      exact answer
    · intro last
      change b.toNat < 128 at last
      rw [ite_eq_right (by omega)]
      refine state_load 1 (by decide) (in1.regs_changed _ f6 ?_)
        code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head rfl
        (v := .ofNat 64 s.cap) fields1.cap ?_
      · rfl
      refine cmp_step code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
        (v := .ofNat 64 s.cap) (w := .ofNat 64 (s.declared + b.toNat % 128 * 128 ^ s.index)) rfl rfl ?_
      intro f8 _ hc
      rw [toNat_small _ (by omega), toNat_small _ bound] at hc
      refine jb_step 201
        code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head rejected_label hc ?_ ?_
      · intro over
        rw [ite_eq_left over]
        exact rejected_exec e s O _ _ _ _ (in1.regs_changed _ f8 rfl) (Untouched.refl _ _)
      · intro fits
        rw [ite_eq_right fits]
        have wanted : Here program 29 (want 1 4) := here_of (Here.of_eq (by decide +kernel)) (by decide)
        exact want_exec e s { s with declared := s.declared + b.toNat % 128 * 128 ^ s.index }
          O [] .header 4 1 4 rfl rfl 29 wanted _ _ _ _ (in1.regs_changed _ f8 rfl) fields1
          (Untouched.refl _ _) (written_empty _ _)
  refine jnz_step 14 code.left.left.left.tail.tail.tail.head digit_label hz ?_ ?_
  · intro other
    refine rest f ?_
    rintro ⟨n, -⟩
    rw [n] at other
    exact other rfl
  · intro last
    have index : s.index = 9 := by
      have := congrArg BitVec.toNat last
      rw [toNat_small _ (by omega)] at this
      exact this
    refine cmp_const_step code.left.left.left.tail.tail.tail.tail.head (w := .ofNat 64 b.toNat) rfl rfl ?_
    intro f' _ hc
    rw [toNat_small _ (by omega)] at hc
    refine jae_step 201 code.left.left.left.tail.tail.tail.tail.tail.head rejected_label hc ?_ ?_
    · intro big
      change ¬ b.toNat < 2 at big
      rw [lengthStep, ite_eq_left ⟨index, by omega⟩]
      exact rejected_exec e s O _ _ _ _ (inside.regs_changed _ f' rfl) (Untouched.refl _ _)
    · intro fine
      change b.toNat < 2 at fine
      exact rest f' (by omega)

end
end SnappyAsm.X64.Receive
