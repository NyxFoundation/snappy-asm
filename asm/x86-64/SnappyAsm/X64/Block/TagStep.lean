import SnappyAsm.X64.Block.TagExpand

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- A whole tag either commits its exact output or rejects without any write. -/
theorem tag_step (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat)
    (inRoom : offset < B.length) (inBound : B.length < 2 ^ 64)
    (within : head.length ≤ declared) (declaredBound : declared < 2 ^ 32)
    (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe)
      (ExpandPost s B head tail p q R declared offset (advanceTag (B.drop offset) declared head))
      ⟨s, (exe).addrOf 52⟩ := by
  refine eventually_trans _ _ _ _
    (tag_parse s B p (Eq ((head ++ tail).At q) ⋆ R) offset inRoom inBound
      regs.cursor regs.finish hm) ?_
  rintro ⟨t, pc⟩ post
  cases parsed : readTag (B.drop offset) with
  | none =>
    rcases post with ⟨saved, post⟩
    simp only [parsed] at post
    have memory := congrArg MachineData.dmem saved
    change t.dmem = s.dmem at memory
    simp only [advanceTag, parsed, Option.bind_none]
    refine Eventually.done _ ⟨bodySaved_of_varint saved, post, ?_, ?_⟩
    · rw [memory]; exact hm
    · exact (congrArg (fun v => v.regs.r8.toBitVec) saved).trans regs.output
  | some tag =>
    exact tag_expand s B head tail p q R declared offset tag parsed inRoom inBound within
      declaredBound outRoom outBound regs hm t pc post

end
end SnappyAsm.X64.Block
