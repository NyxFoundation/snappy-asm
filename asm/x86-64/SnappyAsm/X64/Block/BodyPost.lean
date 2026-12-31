import SnappyAsm.X64.Block.TagStep
import SnappyAsm.X64.Block.BodyEnd
import SnappyAsm.Spec.Block.BodyBounds

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def BodyPost (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (result : Status × List UInt8) (st : MachineState) : Prop :=
  bodySaved st.data = bodySaved s ∧
  st.pc = (exe).addrOf (if result.1 = .ok then 286 else 291) ∧
  (st.data.dmem =⋆ Eq (B.At p) ⋆
    (Eq ((result.2 ++ tail.drop (result.2.length - head.length)).At q) ⋆ R)) ∧
  st.data.regs.r8.toBitVec = q + .ofNat 64 result.2.length

theorem BodyPost.compose (s t : MachineData) (B head next tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (result : Status × List UInt8) (st : MachineState)
    (saved : bodySaved t = bodySaved s) (grow : head.length ≤ next.length)
    (finalGrow : next.length ≤ result.2.length)
    (post : BodyPost t B next (tail.drop (next.length - head.length)) p q R result st) :
    BodyPost s B head tail p q R result st := by
  rcases post with ⟨keep, pc, memory, output⟩
  refine ⟨keep.trans saved, pc, ?_, output⟩
  have total : next.length - head.length + (result.2.length - next.length) =
      result.2.length - head.length := by omega
  simpa only [List.drop_drop, total] using memory

end
end SnappyAsm.X64.Block
