import SnappyAsm.X64.Block.ExpandPost

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem expand_copy_nonzero (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (tag : Tag) (literal : tag.literal = false)
    (nonzero : 0 < tag.offset) (sizeBound : tag.length ≤ 2 ^ 32) (offsetBound : tag.offset < 2 ^ 32)
    (within : head.length ≤ declared) (declaredBound : declared < 2 ^ 32)
    (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (size : s.regs.r11.toBitVec = .ofNat 64 tag.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 tag.offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe)
      (ExpandPost s B head tail p q R declared offset (expandTag tag (B.drop offset) declared head))
      ⟨s, (exe).addrOf 177⟩ := by
  have sizeNat : s.regs.r11.toNat = tag.length := by
    change s.regs.r11.toBitVec.toNat = _
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offsetNat : s.regs.rcx.toNat = tag.offset := by
    change s.regs.rcx.toBitVec.toNat = _
    rw [distance, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have remain : s.regs.r10.toNat = declared - head.length := by
    change s.regs.r10.toBitVec.toNat = _
    rw [regs.remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have available : (s.regs.r8.toBitVec - s.regs.r9.toBitVec).toNat = head.length := by
    rw [regs.output, regs.base, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine eventually_trans _ _ _ _ (copy_bounds_guard s) ?_
  rintro st ⟨f, state⟩
  rw [sizeNat, offsetNat, remain, available] at state
  by_cases bad : head.length < tag.offset ∨ declared - head.length < tag.length
  · rw [ite_eq_left bad] at state
    cases state
    have rejected : expandTag tag (B.drop offset) declared head = none := by
      simp only [expandTag, literal, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · split
        · exfalso; omega
        · rfl
    simp only [rejected]
    exact Eventually.done _ ⟨rfl, rfl, hm, regs.output⟩
  · rw [ite_eq_right bad] at state
    cases state
    have valid : 0 < tag.offset ∧ tag.offset ≤ head.length := by omega
    have space : ¬ head.length + tag.length > declared := by omega
    let accepted := copyAcceptedState s f
    have memory : accepted.dmem =⋆ Eq ((head ++ tail).At q) ⋆ (Eq (B.At p) ⋆ R) := by
      rw [sep_comm_l (Eq ((head ++ tail).At q))]
      exact hm
    refine eventually_weaken _ _ _ _ ?_
      (backref_exec tag.length accepted head tail q (Eq (B.At p) ⋆ R) tag.offset valid
        (by omega) (by omega) outBound regs.output distance size memory)
    rintro st ⟨saved, pc, memory, output, zero⟩
    simp only [ExpandPost, expandTag, space, literal, Bool.false_eq_true, ↓reduceIte,
      valid]
    refine ⟨bodySaved_of_back (s := accepted) saved, pc, ?_, ?_⟩
    · rw [sep_comm_l (Eq (B.At p))]
      simpa only [copyBack_length, Nat.add_sub_cancel_left] using memory
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (congrArg (fun v => v.regs.rsi.toBitVec) saved).trans regs.cursor
      · exact (congrArg (fun v => v.regs.rdx.toBitVec) saved).trans regs.finish
      · simpa only [copyBack_length] using output
      · exact (congrArg (fun v => v.regs.r9.toBitVec) saved).trans regs.base
      · have keep := congrArg (fun v => v.regs.r10.toBitVec) saved
        change st.data.regs.r10.toBitVec = s.regs.r10.toBitVec - s.regs.r11.toBitVec at keep
        rw [keep, regs.remaining, size, copyBack_length,
          BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
        congr 1
        omega

end
end SnappyAsm.X64.Block
