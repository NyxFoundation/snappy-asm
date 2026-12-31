import SnappyAsm.X64.Block.ExpandCopy

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem expand_copy (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (tag : Tag) (literal : tag.literal = false)
    (sizeBound : tag.length ≤ 2 ^ 32) (offsetBound : tag.offset < 2 ^ 32)
    (within : head.length ≤ declared) (declaredBound : declared < 2 ^ 32)
    (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (size : s.regs.r11.toBitVec = .ofNat 64 tag.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 tag.offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe)
      (ExpandPost s B head tail p q R declared offset (expandTag tag (B.drop offset) declared head))
      ⟨s, (exe).addrOf 174⟩ := by
  have equal : s.regs.rcx = 0 ↔ tag.offset = 0 := by
    rw [← UInt64.toBitVec_inj, distance, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tag.offset < 2 ^ 64)]
    rfl
  refine eventually_trans _ _ _ _ (copy_offset_guard s) ?_
  rintro ⟨t, pc⟩ ⟨f, state, target⟩
  cases state
  simp only [equal] at target
  by_cases zero : tag.offset = 0
  · rw [ite_eq_left zero] at target
    have rejected : expandTag tag (B.drop offset) declared head = none := by
      simp [expandTag, literal, zero]
    simp only [rejected]
    exact Eventually.done _ ⟨rfl, target, hm, regs.output⟩
  · rw [ite_eq_right zero] at target
    subst pc
    exact expand_copy_nonzero {s with status := f} B head tail p q R declared offset tag literal
      (by omega) sizeBound offsetBound within declaredBound outRoom outBound (regs.with_flags f) size distance hm

end
end SnappyAsm.X64.Block
