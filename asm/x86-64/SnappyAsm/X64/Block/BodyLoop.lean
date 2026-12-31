import SnappyAsm.X64.Block.BodyEmpty

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Every successful tag consumes input; rejected tags stop before their writes.
The input-length fuel bound proves termination for every valid owned buffer. -/
theorem body_loop (fuel : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (declared offset : Nat)
    (enough : B.length - offset ≤ fuel) (inRoom : offset ≤ B.length)
    (inBound : B.length < 2 ^ 64) (within : head.length ≤ declared)
    (declaredBound : declared < 2 ^ 32) (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe)
      (BodyPost s B head tail p q R (decodeBody fuel (B.drop offset) declared head))
      ⟨s, (exe).addrOf 49⟩ := by
  induction fuel generalizing s head tail offset with
  | zero =>
    have eof : offset = B.length := by omega
    subst offset
    simpa only [List.drop_length] using body_empty 0 s B head tail p q R declared within declaredBound regs hm
  | succ fuel ih =>
    by_cases eof : offset = B.length
    · subst offset
      simpa only [List.drop_length] using
        body_empty (fuel + 1) s B head tail p q R declared within declaredBound regs hm
    · have active : offset < B.length := by omega
      have nonempty : (B.drop offset).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro nil
        have h := congrArg List.length nil
        simp only [List.length_drop, List.length_nil] at h
        omega
      have different : s.regs.rsi ≠ s.regs.rdx := by
        intro equal
        exact eof ((cursor_at_end s p offset B.length inRoom inBound regs.cursor regs.finish).mp equal)
      refine eventually_trans _ _ _ _ (dispatch_guard s) ?_
      rintro ⟨t, pc⟩ ⟨f, state, target⟩
      cases state
      rw [ite_eq_right different] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (tag_step {s with status := f} B head tail p q R declared offset active inBound
          within declaredBound outRoom outBound (regs.with_flags f) hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, post⟩
      rw [decodeBody_advance fuel (B.drop offset) head declared nonempty]
      cases step : advanceTag (B.drop offset) declared head with
      | none =>
        simp only [step] at post
        rcases post with ⟨pc, memory, output⟩
        exact Eventually.done _ ⟨saved, pc, by simpa only [Nat.sub_self, List.drop_zero] using memory, output⟩
      | some result =>
        rcases result with ⟨next, consumed⟩
        simp only [step] at post
        rcases post with ⟨target, memory, registers⟩
        subst pc
        have bounds := advanceTag_bounds (B.drop offset) head next declared consumed step
        simp only [List.length_drop] at bounds
        simp only [List.drop_drop]
        refine eventually_weaken _ _ _ _ ?_
          (ih u next (tail.drop (next.length - head.length)) (offset + consumed)
            (by omega) (by omega)
            bounds.2.1 (by simp only [List.length_drop]; omega)
            (by simp only [List.length_drop]; omega) registers memory)
        intro st post
        exact BodyPost.compose s u B head next tail p q R _ st saved bounds.1
          (body_output_growth fuel (B.drop (offset + consumed)) next declared) post

end
end SnappyAsm.X64.Block
