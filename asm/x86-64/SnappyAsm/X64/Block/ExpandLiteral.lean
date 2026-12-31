import SnappyAsm.X64.Block.ExpandPost

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem expand_literal (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (tag : Tag) (literal : tag.literal = true)
    (positive : 0 < tag.length) (sizeBound : tag.length ≤ 2 ^ 32)
    (inRoom : offset ≤ B.length) (inBound : B.length < 2 ^ 64)
    (within : head.length ≤ declared) (declaredBound : declared < 2 ^ 32)
    (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (size : s.regs.r11.toBitVec = .ofNat 64 (tag.length - 1))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe)
      (ExpandPost s B head tail p q R declared offset (expandTag tag (B.drop offset) declared head))
      ⟨s, (exe).addrOf 95⟩ := by
  have length : s.regs.r11.toBitVec + 1#64 = .ofNat 64 tag.length := by
    rw [size, ← BitVec.ofNat_add, Nat.sub_add_cancel positive]
  have lengthNat : (s.regs.r11.toBitVec + 1#64).toNat = tag.length := by
    rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have remain : s.regs.r10.toNat = declared - head.length := by
    change s.regs.r10.toBitVec.toNat = _
    rw [regs.remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have available : (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat = B.length - offset := by
    rw [regs.finish, regs.cursor, address_gap p _ _ inRoom, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  refine eventually_trans _ _ _ _ (literal_payload_guard s) ?_
  rintro st ⟨f, state⟩
  rw [lengthNat, remain, available] at state
  by_cases space : head.length + tag.length > declared
  · rw [ite_eq_left (by omega)] at state
    cases state
    simp only [expandTag, space, ↓reduceIte]
    exact Eventually.done _ ⟨rfl, rfl, hm, regs.output⟩
  · rw [ite_eq_right (by omega)] at state
    by_cases bytes : tag.length > (B.drop offset).length
    · rw [ite_eq_left (by simpa only [List.length_drop] using bytes)] at state
      cases state
      simp only [expandTag, space, literal, bytes, ↓reduceIte]
      exact Eventually.done _ ⟨rfl, rfl, hm, regs.output⟩
    · rw [ite_eq_right (by simpa only [List.length_drop] using bytes)] at state
      cases state
      let accepted := literalAcceptedState s f
      have acceptedSize : accepted.regs.r11.toBitVec = .ofNat 64 tag.length := length
      refine eventually_weaken _ _ _ _ ?_
        (literal_blocks tag.length accepted B head tail p q R offset
          (by simp only [List.length_drop] at bytes; omega) (by omega) inBound outBound
          regs.cursor regs.output acceptedSize hm)
      rintro st ⟨saved, pc, memory, cursor, output, zero⟩
      have copied : (head ++ (B.drop offset).take tag.length).length = head.length + tag.length := by
        rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
      simp only [ExpandPost, expandTag, space, literal, bytes, ↓reduceIte]
      refine ⟨bodySaved_of_copy (s := accepted) saved, pc, ?_, ?_⟩
      · simpa only [copied, Nat.add_sub_cancel_left] using memory
      · refine ⟨cursor, ?_, ?_, ?_, ?_⟩
        · exact (congrArg (fun v => v.regs.rdx.toBitVec) saved).trans regs.finish
        · simpa only [copied] using output
        · exact (congrArg (fun v => v.regs.r9.toBitVec) saved).trans regs.base
        · have keep := congrArg (fun v => v.regs.r10.toBitVec) saved
          change st.data.regs.r10.toBitVec = s.regs.r10.toBitVec -
            (s.regs.r11.toBitVec + 1#64) at keep
          rw [keep, regs.remaining, length, copied,
            BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
          congr 1
          omega

end
end SnappyAsm.X64.Block
