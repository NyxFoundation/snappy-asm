import SnappyAsm.X64.Block.HeaderExec
import SnappyAsm.X64.Frame.Return

namespace SnappyAsm.X64.Block
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Capacity is checked before reading any tag or touching the output. -/
theorem setup_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (fun st => ∃ f,
      if (qwordAt C 13).toNat < s.regs.r10.toNat then
        st = ⟨stateOf s (s.regs.set64 .rax (qwordAt C 13)) f s.dmem,
          (exe).addrOf 297⟩
      else st = ⟨stateOf s (((s.regs.set64 .rax (qwordAt C 13)).set64 .r8
        (qwordAt C 12)).set64 .r9 (qwordAt C 12)) f s.dmem, (exe).addrOf 49⟩)
      ⟨s, (exe).addrOf 43⟩ := by
  refine label_step rfl ?_
  refine load_step 13 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 104#64 = p + 104#64; rw [hdi]) ?_
  refine cmp_step rfl rfl rfl ?_
  intro f hz hc
  refine jb_step 297 rfl rfl hc ?_ ?_
  · intro small
    change (qwordAt C 13).toNat < s.regs.r10.toNat at small
    exact Eventually.done _ ⟨f, by rw [ite_eq_left small]⟩
  · intro fits
    change ¬ (qwordAt C 13).toNat < s.regs.r10.toNat at fits
    refine load_step 12 rfl hm (by omega) (by omega)
      (by change s.regs.rdi.toBitVec + 96#64 = p + 96#64; rw [hdi]) ?_
    refine move_step rfl rfl ?_
    exact Eventually.done _ ⟨f, by rw [ite_eq_right fits]; rfl⟩

theorem malformed_header_exit (s : MachineData) :
    Eventually (step1 exe) (fun st =>
      Frame.saved st.data = Frame.saved s ∧ st.data.dmem = s.dmem ∧
      st.pc = (exe).addrOf 38 ∧ Length.Results 1 0 0 st.data)
      ⟨s, (exe).addrOf 34⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem capacity_exit (s : MachineData) :
    Eventually (step1 exe) (fun st =>
      Frame.saved st.data = Frame.saved s ∧ st.data.dmem = s.dmem ∧
      st.pc = (exe).addrOf 38 ∧ Length.Results 2 0 0 st.data)
      ⟨s, (exe).addrOf 297⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 38 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem malformed_body_exit (s : MachineData) :
    Eventually (step1 exe) (fun st =>
      Frame.saved st.data = Frame.saved s ∧ st.data.dmem = s.dmem ∧
      st.pc = (exe).addrOf 38 ∧
      Length.Results 1 (s.regs.r8.toBitVec - s.regs.r9.toBitVec) 0 st.data)
      ⟨s, (exe).addrOf 291⟩ := by
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 38 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem successful_body_exit (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      Frame.saved st.data = Frame.saved s ∧ st.data.dmem = s.dmem ∧
      st.pc = (exe).addrOf 38 ∧
      Length.Results 0 (s.regs.r8.toBitVec - s.regs.r9.toBitVec) (qwordAt C 11) st.data)
      ⟨s, (exe).addrOf 286⟩ := by
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine jump_step 38 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end SnappyAsm.X64.Block
