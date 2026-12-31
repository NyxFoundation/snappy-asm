import SnappyAsm.X64.Block.BodyExit
import SnappyAsm.X64.Block.Length.Bounds

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ExecutePost (s : MachineData) (C B output : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (st : MachineState) : Prop :=
  abiSaved st.data = abiSaved s ∧ st.pc = (exe).addrOf 38 ∧
  (∃ final, DecodedOutput B (qwordAt C 13).toNat output final ∧
    (st.data.dmem =⋆ Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
      (Eq (final.At (qwordAt C 12)) ⋆ (tagTable ⋆ R))))) ∧
  Length.Results (.ofNat 64 (decode B (qwordAt C 13).toNat).status.code)
    (.ofNat 64 (decode B (qwordAt C 13).toNat).output.length)
    (.ofNat 64 (decode B (qwordAt C 13).toNat).consumed) st.data

end
end SnappyAsm.X64.Block
