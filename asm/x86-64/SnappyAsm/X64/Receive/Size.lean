import SnappyAsm.X64.Receive.Packed
import SnappyAsm.X64.Block.Length.Correctness

/-! # How much data a frame holds -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive SnappyAsm.Spec Std.ExtHashMap
open SnappyAsm.Spec.Block.Length (decodeLoop)
open Frame

theorem dataStep_reply (s : State) (crc count capacity : Nat) (got : Option (List UInt8)) :
    dataStep s crc count capacity got =
      if maxBlock < count ∨ s.declared - s.produced < count then .rejected
      else if capacity - s.produced < count then .room (s.produced + count) else dataReply s crc count got := by
  cases got <;> rfl

theorem fields_need {H : List UInt8} {s : State} (size : H.length = 96) (encodes : Encodes H s) (v : BitVec 64) :
    Encodes (setQword H 7 v) s ∧ qwordAt (setQword H 7 v) 7 = v := by
  have l : 8 * 7 + 8 ≤ H.length := by omega
  have f := encodes.2
  refine ⟨⟨by rw [qwordAt_setQword_ne _ l (by decide)]; exact encodes.1, ?_⟩, qwordAt_setQword_self _ l⟩
  constructor <;> rw [qwordAt_setQword_ne _ l (by decide)]
  · exact f.cap
  · exact f.declared
  · exact f.index
  · exact f.produced
  · exact f.total
  · exact f.kind

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem room_exec (e : Env) (s : State) (O : List UInt8) (t : MachineData) (H D : List UInt8) (count : Nat)
    (encodes : Encodes H s) (inside : Inside e t H D O)
    (rax : t.regs.rax.toBitVec = .ofNat 64 s.produced) (r10 : t.regs.r10.toBitVec = .ofNat 64 count) :
    Eventually (step1 exe) (Answered e s O (.room (s.produced + count))) ⟨t, (exe).addrOf 196⟩ := by
  have code : Here program 196 [mark "room", ins (.add (.reg .rax) (.reg .r10)), store 56 .rax,
      const .rax 2, jump "return"] := here_of (Here.of_eq (by decide +kernel)) (by decide)
  refine label_step code.head ?_
  refine add_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) code.tail.head
    (v := .ofNat 64 (s.produced + count)) ?_ ?_
  · change t.regs.rax.toBitVec + t.regs.r10.toBitVec = _
    rw [rax, r10, ← BitVec.ofNat_add]
  intro f
  have in1 := inside.regs_changed (t.regs.set64 .rax (.ofNat 64 (s.produced + count))) f (callee_set _ _ rfl)
  refine state_store 7 (by decide) in1 code.tail.tail.head rfl (v := .ofNat 64 (s.produced + count)) (by rfl) ?_
  intro m in2
  refine set_const code.tail.tail.tail.head rfl ?_
  refine Block.jump_whole 203 code.tail.tail.tail.tail.head return_label ?_
  have words := fields_need inside.head encodes (.ofNat 64 (s.produced + count))
  exact Eventually.done _ ⟨rfl, _, _, _, in2.set (r := .rax) _ (callee_set _ _ rfl), Untouched.refl _ _, rfl,
    words.1, words.2, rfl⟩

/-- The size is in R10: within a frame, the message and the output, or not. -/
theorem measured_exec (e : Env) (M : Mem 64 → Prop) (stack : Stacked e M) (s : State) (O : List UInt8)
    (t : MachineData) (H D : List UInt8) (encodes : Encodes H s) (inside : Inside e t H D O) (count : Nat)
    (got : Option (List UInt8)) (kind : s.kind ≤ 1) (four : 4 ≤ e.bytes.length)
    (declared : s.declared < 2 ^ 63) (produced : s.produced ≤ s.declared) (capacity : s.produced ≤ O.length)
    (word10 : qwordAt D 10 = e.input + 4#64) (word11 : qwordAt D 11 = .ofNat 64 (e.bytes.length - 4))
    (how : (s.kind = 1 ∧ count = e.bytes.length - 4 ∧ got = some (e.bytes.drop 4)) ∨
      (s.kind = 0 ∧ ∃ header, Spec.Block.Length.decode (e.bytes.drop 4) = .ok header ∧ header.value = count ∧
        got = block (e.bytes.drop 4) header.value))
    (small : count < 2 ^ 64) (r10 : t.regs.r10.toBitVec = .ofNat 64 count) :
    Eventually (step1 exe) (Answered e s O
      (dataStep s (Spec.Block.littleEndian (e.bytes.take 4)) count O.length got)) ⟨t, (exe).addrOf 140⟩ := by
  have code : Here program 140 (sizeCode.drop 30) := by
    intro j hj
    rw [show 140 + j = 110 + (30 + j) by omega, size_here (30 + j) (by simp at hj; omega), List.getElem?_drop]
  have room := inside.room
  have fields := encodes.2
  rw [dataStep_reply]
  refine label_step code.head ?_
  refine cmp_const_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) code.tail.head r10 rfl ?_
  intro f1 _ h1
  rw [toNat_small _ small] at h1
  have in1 := inside.regs_changed t.regs f1 rfl
  refine jae_step 201 code.tail.tail.head rejected_label h1 ?_ ?_
  · intro big
    change ¬ count < 65537 at big
    rw [ite_eq_left (.inl (by unfold maxBlock; omega))]
    exact rejected_exec e s O _ _ _ _ in1 (Untouched.refl _ _)
  intro block
  change count < 65537 at block
  refine state_load 4 (by decide) in1 code.tail.tail.tail.head rfl fields.produced ?_
  have in2 := in1.set (r := .rax) (.ofNat 64 s.produced) (callee_set _ _ rfl)
  refine state_load 2 (by decide) in2 code.tail.tail.tail.tail.head rfl fields.declared ?_
  refine sub_step (f := f1) code.tail.tail.tail.tail.tail.head (v := .ofNat 64 (s.declared - s.produced))
    (Crc.count_sub _ _ produced) ?_
  intro f2
  refine cmp_step code.tail.tail.tail.tail.tail.tail.head (v := .ofNat 64 (s.declared - s.produced))
    (w := .ofNat 64 count) rfl r10 ?_
  intro f3 _ h3
  rw [toNat_small _ (by omega), toNat_small _ small] at h3
  have in3 := in2.regs_changed (Reg64s.set64 (Reg64s.set64 _ .rcx (.ofNat 64 s.declared)) .rcx
    (.ofNat 64 (s.declared - s.produced))) f3 (by rw [callee_set _ _ rfl, callee_set _ _ rfl])
  refine jb_step 201 code.tail.tail.tail.tail.tail.tail.tail.head rejected_label h3 ?_ ?_
  · intro over
    rw [ite_eq_left (.inr over)]
    exact rejected_exec e s O _ _ _ _ in3 (Untouched.refl _ _)
  intro within
  rw [ite_eq_right (by unfold maxBlock; omega)]
  refine state_load 11 (by decide) in3 code.tail.tail.tail.tail.tail.tail.tail.tail.head rfl inside.word11 ?_
  refine sub_step (f := f3) code.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
    (v := .ofNat 64 (O.length - s.produced)) (Crc.count_sub _ _ capacity) ?_
  intro f4
  refine cmp_step code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
    (v := .ofNat 64 (O.length - s.produced)) (w := .ofNat 64 count) rfl r10 ?_
  intro f5 _ h5
  rw [toNat_small _ (by omega), toNat_small _ small] at h5
  have in4 := in3.regs_changed (Reg64s.set64 (Reg64s.set64 _ .rcx (.ofNat 64 O.length)) .rcx
    (.ofNat 64 (O.length - s.produced))) f5 (by rw [callee_set _ _ rfl, callee_set _ _ rfl])
  refine jb_step 196 code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head room_label h5 ?_ ?_
  · intro full
    rw [ite_eq_left full]
    exact room_exec e s O _ H D count encodes in4 (by rfl) r10
  · intro fits
    rw [ite_eq_right fits]
    exact data_exec e M stack s O _ H D fields in4 count got
      ⟨four, declared, by omega, by omega, word10, word11⟩ kind how (by rfl) r10

/-- The size in front of a compressed block, from byte `index` of it on. -/
theorem varint_exec (fuel index value : Nat) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (t : MachineData) (hi : index ≤ 4) (hf : index + fuel = 5) (hv : value < 2 ^ (7 * index))
    (ho : 4 + index ≤ B.length) (hl : B.length < 2 ^ 64)
    (rsi : t.regs.rsi.toBitVec = p + .ofNat 64 (4 + index)) (rdx : t.regs.rdx.toBitVec = p + .ofNat 64 B.length)
    (r10 : t.regs.r10.toBitVec = .ofNat 64 value) (rcx : t.regs.rcx.toBitVec = .ofNat 64 (7 * index))
    (hm : t.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ g f, st.data = stateOf t g f t.dmem ∧ callee g = callee t.regs ∧
        match decodeLoop fuel index value (B.drop (4 + index)) with
        | .error _ => st.pc = (exe).addrOf 201
        | .ok header => st.pc = (exe).addrOf 140 ∧ g.r10.toBitVec = .ofNat 64 header.value)
      ⟨t, (exe).addrOf 123⟩ := by
  induction fuel generalizing index value t with
  | zero => omega
  | succ fuel ih =>
    have code : Here program 123 (sizeCode.drop 13) := by
      intro j hj
      rw [show 123 + j = 110 + (13 + j) by omega, size_here (13 + j) (by simp at hj; omega), List.getElem?_drop]
    refine label_step code.head ?_
    refine cmp_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) code.tail.head rsi rdx ?_
    intro f1 h1 _
    have ends : (p + BitVec.ofNat 64 (4 + index) = p + BitVec.ofNat 64 B.length) ↔ 4 + index = B.length :=
      Block.Length.address_injective p _ _ (by omega) hl
    refine jz_step 201 code.tail.tail.head rejected_label h1 ?_ ?_
    · intro short
      refine Eventually.done _ ⟨t.regs, f1, rfl, rfl, ?_⟩
      rw [ends.mp short, List.drop_length]
      rfl
    intro more
    have hlt : 4 + index < B.length := by
      have : ¬ 4 + index = B.length := fun h => more (ends.mpr h)
      omega
    have hdrop := List.drop_eq_getElem_cons hlt
    refine load_byte_step (4 + index) code.tail.tail.tail.head hm hlt (by omega)
      (by change t.regs.rsi.toBitVec + 0#64 = _; rw [rsi, BitVec.add_zero]) ?_
    generalize B[4 + index] = byte at hdrop
    have small := byte.toNat_lt
    refine inc_step code.tail.tail.tail.tail.head (v := p + .ofNat 64 (4 + (index + 1))) ?_ ?_
    · change t.regs.rsi.toBitVec + 1#64 = _
      rw [rsi, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    intro f2
    refine cmp_const_step code.tail.tail.tail.tail.tail.head rcx rfl ?_
    intro f3 h3 _
    rw [hdrop]
    have go (f : StatusFlags) (fine : ¬ (index = 4 ∧ 15 < byte.toNat)) :
        Eventually (step1 exe)
          (fun st => ∃ g f, st.data = stateOf t g f t.dmem ∧ callee g = callee t.regs ∧
            match decodeLoop (fuel + 1) index value (byte :: B.drop (4 + index + 1)) with
            | .error _ => st.pc = (exe).addrOf 201
            | .ok header => st.pc = (exe).addrOf 140 ∧ g.r10.toBitVec = .ofNat 64 header.value)
          ⟨stateOf t ((t.regs.set64 .r11 (.ofNat 64 byte.toNat)).set64 .rsi (p + .ofNat 64 (4 + (index + 1)))) f t.dmem,
            (exe).addrOf 132⟩ := by
      have code : Here program 132 (sizeCode.drop 22) := by
        intro j hj
        rw [show 132 + j = 110 + (22 + j) by omega, size_here (22 + j) (by simp at hj; omega), List.getElem?_drop]
      have guard : ¬ (index == 4 && decide (byte.toNat > 15)) = true := by
        simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using fine
      refine label_step code.head ?_
      refine move_step code.tail.head (v := .ofNat 64 byte.toNat) rfl ?_
      refine and_const_step code.tail.tail.head ?_
      intro f4
      refine shl_cl_step (count := 7 * index) code.tail.tail.tail.head
        (by change ((t.regs.rcx.toBitVec.take 8).toNat &&& 63) = _
            rw [rcx]; exact Block.Length.shift_count index hi) (by omega) ?_
      intro f5
      refine or_step code.tail.tail.tail.tail.head ?_
      intro f6
      refine add_const_step code.tail.tail.tail.tail.tail.head (w := .ofNat 64 (7 * (index + 1)))
        (by change t.regs.rcx.toBitVec + 7#64 = _; rw [rcx, Nat.mul_add]; exact (BitVec.ofNat_add _ _).symm) ?_
      intro f7
      refine cmp_const_step code.tail.tail.tail.tail.tail.tail.head (w := .ofNat 64 byte.toNat) rfl rfl ?_
      intro f8 _ h8
      rw [toNat_small _ (by omega)] at h8
      have sum : t.regs.r10.toBitVec ||| ((BitVec.ofNat 64 byte.toNat &&& 127#64) <<< (7 * index)) =
          .ofNat 64 (value + byte.toNat % 128 * 2 ^ (7 * index)) := by
        rw [r10, low_seven, Block.Length.append_digit value _ _ hv]
      refine jae_step 123 code.tail.tail.tail.tail.tail.tail.tail.head varint_label h8 ?_ ?_
      · intro big
        change ¬ byte.toNat < 128 at big
        have below : index < 4 := by
          refine Classical.byContradiction fun c => fine ⟨by omega, by omega⟩
        have next := Block.Length.digit_bound value (byte.toNat % 128) (7 * index) hv (Nat.mod_lt _ (by decide))
        refine eventually_weaken _ _ _ _ ?_ (ih (index + 1) (value + byte.toNat % 128 * 2 ^ (7 * index)) _
          (by omega) (by omega) (by rw [Nat.mul_add, Nat.mul_one]; exact next) (by omega) ?_ rdx ?_ ?_ hm)
        · rintro st ⟨g, f, data, keep, result⟩
          refine ⟨g, f, data, keep.trans (by lost_only), ?_⟩
          simp only [decodeLoop, guard, Bool.false_eq_true, ite_false, big]
          exact result
        · rfl
        · exact sum
        · rfl
      · intro last
        change byte.toNat < 128 at last
        refine Eventually.done _ ⟨_, f8, rfl, by lost_only, ?_⟩
        simp only [decodeLoop, guard, Bool.false_eq_true, ite_false, last, ite_true]
        exact ⟨trivial, sum⟩
    refine jnz_step 132 code.tail.tail.tail.tail.tail.tail.head varint_byte_label h3 ?_ ?_
    · intro other
      refine go f3 ?_
      rintro ⟨rfl, -⟩
      exact other rfl
    · intro fifth
      have last : index = 4 := (Block.Length.index_is_last index hi).mp fifth
      refine cmp_const_step code.tail.tail.tail.tail.tail.tail.tail.head (w := .ofNat 64 byte.toNat) rfl rfl ?_
      intro f4 _ h4
      rw [toNat_small _ (by omega)] at h4
      refine jae_step 201 code.tail.tail.tail.tail.tail.tail.tail.tail.head rejected_label h4 ?_ ?_
      · intro big
        change ¬ byte.toNat < 16 at big
        refine Eventually.done _ ⟨_, f4, rfl, by lost_only, ?_⟩
        have bad : (index == 4 && decide (byte.toNat > 15)) = true := by
          simp only [last, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; omega
        simp only [decodeLoop, bad, ite_true]
      · intro fine
        change byte.toNat < 16 at fine
        exact go f4 (by omega)

end
end SnappyAsm.X64.Receive
