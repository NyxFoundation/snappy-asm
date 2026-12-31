import SnappyAsm.X64.Block.RepeatStep

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem repeat_tail_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11 = 0 then 417 else 279))
      ⟨s, (exe).addrOf 276⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jz_step 417 rfl rfl hz ?_ ?_
  · intro zero
    have zero' : s.regs.r11 = 0 := UInt64.toBitVec_inj.mp zero
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left zero']⟩
  · intro nonzero
    have nonzero' : s.regs.r11 ≠ 0 := fun h => nonzero (congrArg UInt64.toBitVec h)
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right nonzero']⟩

theorem repeat_word_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11.toNat < 8 then 276 else 272))
      ⟨s, (exe).addrOf 269⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jb_step 276 rfl rfl hc ?_ ?_
  · intro small
    change s.regs.r11.toNat < 8 at small
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left small]⟩
  · intro big
    change ¬ s.regs.r11.toNat < 8 at big
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right big]⟩

end
end SnappyAsm.X64.Block
