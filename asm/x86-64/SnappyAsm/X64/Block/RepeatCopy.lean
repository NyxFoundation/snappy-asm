import SnappyAsm.X64.Block.RepeatWords
import SnappyAsm.X64.Block.BackrefPost

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem repeat_copy (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (valid : 0 < head.length)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefPost s head tail q R 1 count (by omega))
      ⟨s, (exe).addrOf 258⟩ := by
  refine eventually_trans _ _ _ _ (repeat_setup s head tail q R valid bound output hm) ?_
  rintro ⟨u, pc⟩ ⟨saved, rfl, value⟩
  have keep := congrArg backSaved saved
  have mem := congrArg MachineData.dmem saved
  change u.dmem = s.dmem at mem
  have out : u.regs.r8.toBitVec = q + .ofNat 64 head.length :=
    (congrArg (fun v => v.regs.r8.toBitVec) saved).trans output
  have rem : u.regs.r11.toBitVec = .ofNat 64 count :=
    (congrArg (fun v => v.regs.r11.toBitVec) saved).trans remaining
  refine eventually_weaken _ _ _ _ ?_
    (repeat_words count u head tail head[head.length - 1] q R valid room bound out value rem
      (by rw [mem]; exact hm))
  rintro st ⟨saved', pc, memory, out, zero⟩
  have keep' := congrArg backSaved saved'
  refine ⟨keep'.trans keep, pc, ?_, out, zero⟩
  simpa only [copyBack_one count head valid] using memory

end
end SnappyAsm.X64.Block
