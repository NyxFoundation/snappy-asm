import SnappyAsm.X64.Frame.Crc.Finish

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

set_option maxRecDepth 4096

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem table_address_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧ st.pc = (exe).addrOf 1 ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r11 = s.regs.r11 ∧
        st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.r8.toBitVec = ((exe).addrOf 87).toBitVec) ⟨s, (exe).addrOf 0⟩ := by
  refine lea_rip_step 87 rfl rfl ?_
  generalize ((exe).addrOf 87).toBitVec = table
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem select_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (loopStart s.regs.r11.toNat)) ⟨s, (exe).addrOf 1⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hcf
  refine jb_step 60 rfl rfl hcf ?_ ?_
  · intro hlt
    change s.regs.r11.toNat < 16 at hlt
    exact Eventually.done _ ⟨f, rfl, by simp only [loopStart, hlt, ↓reduceIte]⟩
  · intro hge
    change ¬ s.regs.r11.toNat < 16 at hge
    exact Eventually.done _ ⟨f, rfl, by simp only [loopStart, hge, ↓reduceIte]⟩

theorem publish_here : Here tableProgram 72 publishCode := Here.of_eq (by rfl)

end
end SnappyAsm.X64.Frame.Crc
