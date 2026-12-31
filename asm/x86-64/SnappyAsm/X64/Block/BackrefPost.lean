import SnappyAsm.X64.Block.BackrefWords

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Public copy postcondition permits scratch RCX to hold a widened period. -/
def BackrefPost (s : MachineData) (head tail : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (offset count : Nat) (valid : 0 < offset ∧ offset ≤ head.length)
    (st : MachineState) : Prop :=
  backSaved st.data = backSaved s ∧ st.pc = (exe).addrOf 417 ∧
  (st.data.dmem =⋆ Eq ((copyBack count head offset valid ++ tail.drop count).At q) ⋆ R) ∧
  st.data.regs.r8.toBitVec = q + .ofNat 64 (head.length + count) ∧ st.data.regs.r11 = 0

theorem BackrefCopyPost.result {s : MachineData} {head tail : List UInt8} {q : BitVec 64}
    {R : Mem 64 → Prop} {offset count : Nat} {valid : 0 < offset ∧ offset ≤ head.length}
    {st : MachineState} (h : BackrefCopyPost s head tail q R offset count valid st) :
    BackrefPost s head tail q R offset count valid st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end
end SnappyAsm.X64.Block
