import SnappyAsm.X64.Block.TagStep
import SnappyAsm.X64.Block.BodyEnd
import SnappyAsm.X64.Block.Park
import SnappyAsm.Spec.Block.BodyBounds
import SnappyAsm.Spec.Block.Follows

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The decoder is past its loop with the caller's registers back. The bytes `rest` behind the
completed tags are the old ones from the declared length on. -/
def BodyPost (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared : Nat) (result : Status × List UInt8) (st : MachineState) :
    Prop :=
  bodySaved st.data = bodySaved s ∧ Unparked s st.data.regs ∧
  st.pc = (exe).addrOf (if result.1 = .ok then 286 else 291) ∧
  st.data.regs.r8.toBitVec = q + .ofNat 64 result.2.length ∧
  ∃ rest, Follows head tail result.2 rest declared ∧
    (st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq ((result.2 ++ rest).At q) ⋆ R))

theorem BodyPost.compose {s t : MachineData} {B head next tail rest : List UInt8}
    {p q : BitVec 64} {R : Mem 64 → Prop} {declared : Nat} {result : Status × List UInt8}
    {st : MachineState} (saved : bodySaved t = bodySaved s)
    (first : Follows head tail next rest declared)
    (post : BodyPost t B next rest p q R declared result st) :
    BodyPost s B head tail p q R declared result st := by
  rcases post with ⟨keep, back, pc, output, last, follows, memory⟩
  exact ⟨keep.trans saved, back.of_body saved, pc, output, last, first.trans follows, memory⟩

end
end SnappyAsm.X64.Block
