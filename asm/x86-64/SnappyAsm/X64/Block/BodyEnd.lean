import SnappyAsm.X64.Block.BodyState

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem body_end_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r10 = 0 then 286 else 291))
      ⟨s, (exe).addrOf 283⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jnz_step 291 rfl rfl hz ?_ ?_
  · intro nonzero
    have different : s.regs.r10 ≠ 0 := fun h => nonzero (congrArg UInt64.toBitVec h)
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right different]⟩
  · intro zero
    have equal : s.regs.r10 = 0 := UInt64.toBitVec_inj.mp zero
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left equal]⟩

end
end SnappyAsm.X64.Block
