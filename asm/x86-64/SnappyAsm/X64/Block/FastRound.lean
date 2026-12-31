import SnappyAsm.X64.Block.FastRepeat
import SnappyAsm.X64.Block.FastLong

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The table of tag bytes, linked right after the instructions. -/
abbrev tagTable : Mem 64 → Prop := Eq (tagTableBytes.At ((exe).addrOf 535).toBitVec)

theorem FastPost.after {s t : MachineData} {B head tail : List UInt8} {p q : BitVec 64}
    {R : Mem 64 → Prop} {declared offset : Nat} {st : MachineState}
    (saved : fastSaved t = fastSaved s) (post : FastPost t B head tail p q R declared offset st) :
    FastPost s B head tail p q R declared offset st := by
  have memory := congrArg MachineData.dmem saved
  change t.dmem = s.dmem at memory
  refine ⟨post.1.trans (bodySaved_of_fast saved), ?_⟩
  rcases post.2 with ⟨pc, same, regs⟩ | taken
  · exact .inl ⟨pc, same.trans memory, regs⟩
  · exact .inr taken

/-- From the head of the loop: the fast path takes a whole tag, or leaves it to the slow path. -/
theorem fast_round (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (inRoom : offset ≤ B.length)
    (inBound : B.length < 2 ^ 64) (outRoom : declared - head.length ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64) (declaredBound : declared < 2 ^ 32)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ (tagTable ⋆ R))) :
    Eventually (step1 exe) (FastPost s B head tail p q (tagTable ⋆ R) declared offset)
      ⟨s, (exe).addrOf 417⟩ := by
  refine eventually_trans _ _ _ _ (fast_parse s B p q (Eq ((head ++ tail).At q) ⋆ R) head.length
    declared offset inRoom inBound declaredBound regs
    (by rw [sep_comm_l (Eq ((head ++ tail).At q))] at hm; exact hm)) ?_
  rintro ⟨t, pc⟩ ⟨saved, target⟩
  have memory := congrArg MachineData.dmem saved
  change t.dmem = s.dmem at memory
  have regs' := regs.after_fast saved
  have hm' := memory ▸ hm
  refine eventually_weaken _ (FastPost t B head tail p q (tagTable ⋆ R) declared offset) _ _
    (fun st post => post.after saved) ?_
  rcases target with rfl | ⟨rfl, left, room, fields⟩
  · exact Eventually.done _ ⟨rfl, .inl ⟨rfl, rfl, regs'⟩⟩
  refine eventually_trans _ _ _ _ (fast_copy t B head tail p q _ declared offset room inBound left
    outRoom bound declaredBound regs' fields hm') ?_
  rintro st (done | ⟨near, f, rfl⟩)
  · exact Eventually.done _ done
  refine eventually_trans _ _ _ _ (fast_repeat {t with status := f} B head tail p q _ declared offset
    room left outRoom bound (regs'.with_flags f)
    ⟨fields.distance, fields.length, fields.kind, fields.afterLiteral, fields.afterCopy,
      fields.payload⟩ near hm') ?_
  rintro st (done | ⟨f', rfl⟩)
  · exact Eventually.done _ (done.after (s := t) rfl)
  exact eventually_weaken _ _ _ _ (fun st post => FastPost.after (s := t) rfl post)
    (fast_long {t with status := f'} B head tail p q _ declared offset room inBound outRoom bound
      (regs'.with_flags f') hm')

end
end SnappyAsm.X64.Block
