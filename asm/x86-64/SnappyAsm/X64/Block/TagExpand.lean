import SnappyAsm.X64.Block.ExpandLiteral
import SnappyAsm.X64.Block.ExpandCopyGuard
import SnappyAsm.Spec.Block.Advance

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem ExpandPost.after_parse (s t : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (declared offset fields : Nat)
    (result : Option (List UInt8 × Nat)) (st : MachineState)
    (saved : Length.varintSaved t = Length.varintSaved s)
    (post : ExpandPost t B head tail p q R declared (offset + fields) result st) :
    ExpandPost s B head tail p q R declared offset
      (result.map (fun (next, count) => (next, fields + count))) st := by
  rcases post with ⟨keep, post⟩
  refine ⟨keep.trans (bodySaved_of_varint saved), ?_⟩
  cases result with
  | none => exact post
  | some result =>
    rcases result with ⟨next, count⟩
    rcases post with ⟨pc, memory, regs⟩
    exact ⟨pc, memory, by simpa only [Nat.add_assoc] using regs⟩

theorem tag_expand (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (tag : Tag)
    (parsed : readTag (B.drop offset) = some tag)
    (inRoom : offset < B.length) (inBound : B.length < 2 ^ 64)
    (within : head.length ≤ declared) (declaredBound : declared < 2 ^ 32)
    (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R))
    (t : MachineData) (pc : Int64) (post : TagParsedPost s (B.drop offset) ⟨t, pc⟩) :
    Eventually (step1 exe)
      (ExpandPost s B head tail p q R declared offset (advanceTag (B.drop offset) declared head))
      ⟨t, pc⟩ := by
  rcases post with ⟨saved, post⟩
  simp only [parsed] at post
  rcases post with ⟨target, size, distance, cursor⟩
  have bounds := tag_bounds (B.drop offset) tag parsed
  have values := tag_value_bounds (B.drop offset) tag parsed
  have next : t.regs.rsi.toBitVec = p + .ofNat 64 (offset + tag.consumed) := by
    rw [cursor, regs.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
  have memory : t.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R) := by
    have h := congrArg MachineData.dmem saved
    change t.dmem = s.dmem at h
    rw [h]; exact hm
  simp only [advanceTag, parsed, Option.bind_some, List.drop_drop]
  apply eventually_weaken _ _ _ _
    (fun st result => ExpandPost.after_parse s t B head tail p q R declared offset
      tag.consumed _ st saved result)
  by_cases literal : tag.literal = true
  · simp only [literal, ↓reduceIte] at target size
    subst pc
    exact expand_literal t B head tail p q R declared (offset + tag.consumed) tag literal
      bounds.1 values.1 (by simp only [List.length_drop] at bounds; omega) inBound within
      declaredBound outRoom outBound (regs.after_parse saved next) size memory
  · have copy : tag.literal = false := by cases h : tag.literal <;> simp_all
    simp only [copy, Bool.false_eq_true, ↓reduceIte] at target size
    subst pc
    exact expand_copy t B head tail p q R declared (offset + tag.consumed) tag copy
      values.1 values.2 within declaredBound outRoom outBound (regs.after_parse saved next)
      size (distance copy) memory

end
end SnappyAsm.X64.Block
