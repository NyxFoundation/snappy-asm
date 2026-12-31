import SnappyAsm.X64.Block.BodyState
import SnappyAsm.Spec.Block.Expand

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Rejection keeps the completed prefix and every byte after it. -/
def ExpandPost (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat)
    (result : Option (List UInt8 × Nat)) (st : MachineState) : Prop :=
  bodySaved st.data = bodySaved s ∧
  match result with
  | none => st.pc = (exe).addrOf 410 ∧
      (st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) ∧
      st.data.regs.r8.toBitVec = q + .ofNat 64 head.length
  | some (next, consumed) => st.pc = (exe).addrOf 417 ∧
      (st.data.dmem =⋆ Eq (B.At p) ⋆
        (Eq ((next ++ tail.drop (next.length - head.length)).At q) ⋆ R)) ∧
      BodyRegisters st.data p q B.length next.length declared (offset + consumed)

end
end SnappyAsm.X64.Block
