import SnappyAsm.X64.Block.BodyLoop
import SnappyAsm.X64.Block.Model

namespace SnappyAsm.X64.Block
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem frameSaved_of_body {s t : MachineData}
    (saved : bodySaved t = bodySaved s) : Frame.saved t = Frame.saved s := by
  have h := congrArg Frame.saved saved
  exact h

theorem frameSaved_of_length {s t : MachineData}
    (saved : Length.saved t = Length.saved s) : Frame.saved t = Frame.saved s := by
  have h := congrArg Frame.saved saved
  exact h

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem body_exit (s : MachineData) (C : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (status : Status) (produced : Nat)
    (statusBound : status = .ok ∨ status = .malformed) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (output : s.regs.r8.toBitVec = q + .ofNat 64 produced)
    (base : s.regs.r9.toBitVec = q) (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      Frame.saved st.data = Frame.saved s ∧ st.data.dmem = s.dmem ∧
      st.pc = (exe).addrOf 38 ∧
      Length.Results (.ofNat 64 status.code) (.ofNat 64 produced)
        (if status = .ok then qwordAt C 11 else 0#64) st.data)
      ⟨s, (exe).addrOf (if status = .ok then 286 else 291)⟩ := by
  have count : s.regs.r8.toBitVec - s.regs.r9.toBitVec = .ofNat 64 produced := by
    rw [output, base, BitVec.add_comm, BitVec.add_sub_cancel]
  rcases statusBound with rfl | rfl
  · exact eventually_weaken _ _ _ _ (fun st post => by simpa [count, Status.code] using post)
      (successful_body_exit s C p R hC hdi hm)
  · exact eventually_weaken _ _ _ _ (fun st post => by simpa [count, Status.code] using post)
      (malformed_body_exit s)

end
end SnappyAsm.X64.Block
