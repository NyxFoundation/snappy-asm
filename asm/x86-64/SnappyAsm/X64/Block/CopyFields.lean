import SnappyAsm.X64.Block.LiteralFields

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def CopyFieldsPost (s : MachineData) (B : List UInt8) (offset count : Nat)
    (st : MachineState) : Prop :=
  Length.varintSaved st.data = Length.varintSaved s ∧ st.pc = (exe).addrOf 174 ∧
  st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + .ofNat 64 count ∧
  st.data.regs.r11.toBitVec = s.regs.r11.toBitVec + 1#64 ∧
  st.data.regs.rcx.toBitVec = .ofNat 64 (littleEndian ((B.drop offset).take count))

theorem copy_read2 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset + 2 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (CopyFieldsPost s B offset 2) ⟨s, (exe).addrOf 162⟩ := by
  refine load_half_step offset rfl hm room bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine add_const_step rfl rfl ?_
  intro f1
  refine inc_step rfl rfl ?_
  intro f2
  refine jump_step 174 rfl rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact half_value _ (slice_length B offset 2 room)

theorem copy_read4 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset + 4 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (CopyFieldsPost s B offset 4) ⟨s, (exe).addrOf 171⟩ := by
  refine load_dword_step offset rfl hm room bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine add_const_step rfl rfl ?_
  intro f1
  refine inc_step rfl rfl ?_
  intro f2
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact dword_value _ (slice_length B offset 4 room)

theorem copy1_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.rsi = s.regs.rdx then 410 else 148))
      ⟨s, (exe).addrOf 145⟩ := by
  refine label_step rfl ?_
  refine cmp_step rfl rfl rfl ?_
  intro f hz hc
  refine jz_step 410 rfl rfl hz ?_ ?_
  · intro equal
    have equal' : s.regs.rsi = s.regs.rdx := UInt64.toBitVec_inj.mp equal
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left equal']⟩
  · intro different
    have different' : s.regs.rsi ≠ s.regs.rdx := fun h => different (congrArg UInt64.toBitVec h)
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right different']⟩

theorem copy2_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with regs := {s.regs with rax := ⟨s.regs.rdx.toBitVec -
        s.regs.rsi.toBitVec⟩}, status := f} ∧
      st.pc = (exe).addrOf
        (if (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < 2 then 410 else 162))
      ⟨s, (exe).addrOf 157⟩ := by
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine cmp_const_step rfl rfl rfl ?_
  intro f2 hz hc
  refine jb_step 410 rfl rfl hc ?_ ?_
  · intro short
    change (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < 2 at short
    exact Eventually.done _ ⟨f2, rfl, by rw [ite_eq_left short]⟩
  · intro fits
    change ¬ (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < 2 at fits
    exact Eventually.done _ ⟨f2, rfl, by rw [ite_eq_right fits]⟩

theorem copy4_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with regs := {s.regs with rax := ⟨s.regs.rdx.toBitVec -
        s.regs.rsi.toBitVec⟩}, status := f} ∧
      st.pc = (exe).addrOf
        (if (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < 4 then 410 else 171))
      ⟨s, (exe).addrOf 166⟩ := by
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine cmp_const_step rfl rfl rfl ?_
  intro f2 hz hc
  refine jb_step 410 rfl rfl hc ?_ ?_
  · intro short
    change (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < 4 at short
    exact Eventually.done _ ⟨f2, rfl, by rw [ite_eq_left short]⟩
  · intro fits
    change ¬ (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < 4 at fits
    exact Eventually.done _ ⟨f2, rfl, by rw [ite_eq_right fits]⟩

end
end SnappyAsm.X64.Block
