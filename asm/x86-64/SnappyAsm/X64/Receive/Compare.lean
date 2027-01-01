import SnappyAsm.X64.Receive.Called

/-! # The checksum against the one in the frame -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive SnappyAsm.Spec Std.ExtHashMap
open Frame

theorem littleEndian_bytes (bytes : List UInt8) : Spec.Block.littleEndian bytes = Nat.ofBytes bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih => rw [Spec.Block.littleEndian, ih, Nat.ofBytes_cons]; omega

/-- The context of the called programs first. -/
theorem Inside.scratch_first {e : Env} {t : MachineData} {H D O : List UInt8} (h : Inside e t H D O) :
    t.dmem =⋆ Eq (D.At (e.context + 96#64)) ⋆ (Eq (H.At e.context) ⋆ (Eq (e.bytes.At e.input) ⋆
      (Eq (O.At e.output) ⋆ e.rest))) := by
  have hm := h.memory
  rw [sep_comm_l (Eq (H.At _))] at hm
  exact hm

/-- Another scratch context and output, as after a call. -/
theorem Inside.replace {e : Env} {t u : MachineData} {H D O D' O' : List UInt8} (h : Inside e t H D O)
    (regs : callee u.regs = callee t.regs) (df : u.df = false) (scratch : D'.length = 256)
    (size : O'.length = O.length)
    (memory : u.dmem =⋆ Eq (H.At e.context) ⋆ (Eq (D'.At (e.context + 96#64)) ⋆
      (Eq (e.bytes.At e.input) ⋆ (Eq (O'.At e.output) ⋆ e.rest)))) : Inside e u H D' O' :=
  ⟨regs.trans h.regs, h.rbx, df, h.head, scratch, h.size, by rw [size]; exact h.room, h.word8, h.word9,
    h.word10, by rw [size]; exact h.word11, memory⟩

theorem written_slice (O new : List UInt8) (start : Nat) (room : start + new.length ≤ O.length) :
    Written (Block.replaceSlice O new start) start new := by
  have front : (O.take start).length = start := by simp; omega
  rw [Written, Block.replaceSlice, List.drop_left' front, List.take_left' rfl]

theorem untouched_slice (s : State) (O new : List UInt8) (fits : s.produced + new.length ≤ O.length)
    (within : s.produced + new.length ≤ s.declared) :
    Untouched s O (Block.replaceSlice O new s.produced) := by
  have front : (O.take s.produced).length = s.produced := by simp; omega
  refine ⟨Block.replaceSlice_length O new s.produced fits, ?_, ?_⟩
  · rw [Block.replaceSlice, List.take_left' front]
  · rw [Block.replaceSlice, ← List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.drop_drop]
    congr 1
    simp only [List.length_append, front]
    omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem scratch_load {post : MachineState → Prop} {e : Env} {t : MachineData} {H D O : List UInt8} {i : Nat}
    {r : Reg64} {d : Int64} (j : Nat) (hj : j < 32) (inside : Inside e t H D O)
    (code : program[i]? = some (load r d)) (hd : d.toBitVec = 96#64 + .ofNat 64 (8 * j)) {v : BitVec 64}
    (hv : qwordAt D j = v)
    (h : Eventually (step1 exe) post ⟨{ t with regs := t.regs.set64 r v }, (exe).addrOf (i + 1)⟩) :
    Eventually (step1 exe) post ⟨t, (exe).addrOf i⟩ := by
  subst hv
  refine load_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) j code inside.scratch_first
    (by rw [inside.scratch]; omega) (by rw [inside.scratch]; decide) ?_ h
  change t.regs.rbx.toBitVec + _ = _
  rw [inside.base, hd, BitVec.add_assoc]

theorem scratch_store {post : MachineState → Prop} {e : Env} {t : MachineData} {H D O : List UInt8} {i : Nat}
    {r : Reg64} {d : Int64} (j : Nat) (hj : j < 32) (inside : Inside e t H D O)
    (code : program[i]? = some (store d r)) (hd : d.toBitVec = 96#64 + .ofNat 64 (8 * j)) {v : BitVec 64}
    (hv : t.regs.get64 r = v)
    (h : ∀ m, Inside e { t with dmem := m } H (setQword D j v) O →
      Eventually (step1 exe) post ⟨{ t with dmem := m }, (exe).addrOf (i + 1)⟩) :
    Eventually (step1 exe) post ⟨t, (exe).addrOf i⟩ := by
  refine store_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) j code inside.scratch_first
    (by rw [inside.scratch]; omega) (by rw [inside.scratch]; decide) ?_ hv ?_
  · change t.regs.rbx.toBitVec + _ = _
    rw [inside.base, hd, BitVec.add_assoc]
  · intro m hm
    rw [sep_comm_l (Eq ((setQword D j v).At _))] at hm
    refine h m (inside.replace rfl inside.df ?_ rfl hm)
    rw [length_setQword v (by rw [inside.scratch]; omega)]
    exact inside.scratch

theorem same_sum (crc : BitVec 32) (bytes : List UInt8) (four : bytes.length = 4) :
    (crc.zeroExtend 64 = .ofNat 64 (Nat.ofBytes bytes)) ↔ crc.toNat = Spec.Block.littleEndian bytes := by
  have small := ofBytes_bound bytes
  rw [four] at small
  have := crc.isLt
  rw [littleEndian_bytes, ← BitVec.toNat_inj, toNat_small _ (by omega), BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

/-- Both checksums are in registers. -/
theorem decide_exec (e : Env) (s : State) (O new : List UInt8) (t : MachineData) (H D : List UInt8)
    (fields : Fields H s) (inside : Inside e t H D (Block.replaceSlice O new s.produced))
    (crc : BitVec 32) (bytes : List UInt8) (four : bytes.length = 4)
    (rax : t.regs.rax.toBitVec = crc.zeroExtend 64) (rcx : t.regs.rcx.toBitVec = .ofNat 64 (Nat.ofBytes bytes))
    (length : qwordAt D 12 = .ofNat 64 new.length) (declared : s.declared < 2 ^ 64)
    (fits : s.produced + new.length ≤ O.length) (within : s.produced + new.length ≤ s.declared) :
    Eventually (step1 exe) (Answered e s O
      (if crc.toNat = Spec.Block.littleEndian bytes
       then next { s with produced := s.produced + new.length } new else .rejected))
      ⟨t, (exe).addrOf 176⟩ := by
  have code : Here program 176 (dataCode.drop 24) := by
    intro j hj
    rw [show 176 + j = 152 + (24 + j) by omega, data_here (24 + j) (by simp at hj; omega), List.getElem?_drop]
  have untouched := untouched_slice s O new fits within
  refine cmp_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) code.head rax rcx ?_
  intro f hz _
  have in1 := inside.regs_changed t.regs f rfl
  refine jnz_step 201 code.tail.head rejected_label hz ?_ ?_
  · intro wrong
    rw [ite_eq_right (fun h => wrong ((same_sum crc bytes four).mpr h))]
    exact rejected_exec e s O _ _ _ _ in1 untouched
  intro right
  rw [ite_eq_left ((same_sum crc bytes four).mp right)]
  refine state_load 4 (by decide) in1 code.tail.tail.head rfl fields.produced ?_
  have in2 := in1.set (r := .rax) (.ofNat 64 s.produced) (callee_set _ _ rfl)
  refine scratch_load 12 (by decide) in2 code.tail.tail.tail.head rfl length ?_
  have in3 := in2.set (r := .rcx) (.ofNat 64 new.length) (callee_set _ _ rfl)
  refine add_step (f := f) code.tail.tail.tail.tail.head
    (v := .ofNat 64 (s.produced + new.length)) (BitVec.ofNat_add _ _).symm ?_
  intro f'
  refine state_store 4 (by decide) (in3.regs_changed _ f' (callee_set _ _ rfl))
    code.tail.tail.tail.tail.tail.head rfl rfl ?_
  intro m in4
  exact next_exec e s { s with produced := s.produced + new.length } O new _ _ _ _ in4
    (fields.set_produced inside.head _) (by change s.produced + new.length < _; omega) declared untouched
    (written_slice O new s.produced fits)

/-- The data `new` is in the output and its checksum in the scratch context. -/
theorem compare_exec (e : Env) (s : State) (O new : List UInt8) (t : MachineData) (H D : List UInt8)
    (fields : Fields H s) (inside : Inside e t H D (Block.replaceSlice O new s.produced))
    (crc : qwordAt D 11 = (maskedCrc32c new).zeroExtend 64) (length : qwordAt D 12 = .ofNat 64 new.length)
    (four : 4 ≤ e.bytes.length) (declared : s.declared < 2 ^ 64)
    (fits : s.produced + new.length ≤ O.length) (within : s.produced + new.length ≤ s.declared) :
    Eventually (step1 exe) (Answered e s O
      (if (maskedCrc32c new).toNat = Spec.Block.littleEndian (e.bytes.take 4)
       then next { s with produced := s.produced + new.length } new else .rejected))
      ⟨t, (exe).addrOf 172⟩ := by
  have code : Here program 172 (dataCode.drop 20) := by
    intro j hj
    rw [show 172 + j = 152 + (20 + j) by omega, data_here (20 + j) (by simp at hj; omega), List.getElem?_drop]
  refine label_step code.head ?_
  have inside := inside.regs_changed t.regs t.status rfl
  refine state_load 8 (by decide) inside code.tail.head rfl inside.word8 ?_
  have in1 := inside.set (r := .rsi) e.input (callee_set _ _ rfl)
  refine Block.load_dword_step (f := t.status) 0 code.tail.tail.head in1.input_first (by omega)
    (by have := inside.size; omega) (congrArg (e.input + ·) (by decide)) ?_
  rw [List.drop_zero, dword_nat _ (by simp; omega)]
  have in2 := in1.set (r := .rcx) (.ofNat 64 (Nat.ofBytes (e.bytes.take 4))) (callee_set _ _ rfl)
  refine scratch_load 11 (by decide) in2 code.tail.tail.tail.head rfl crc ?_
  have in3 := in2.set (r := .rax) ((maskedCrc32c new).zeroExtend 64) (callee_set _ _ rfl)
  exact decide_exec e s O new _ H D fields in3 (maskedCrc32c new) (e.bytes.take 4) (by simp; omega)
    (by rfl) (by rfl) length declared fits within

end
end SnappyAsm.X64.Receive
