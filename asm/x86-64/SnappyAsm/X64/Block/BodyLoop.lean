import SnappyAsm.X64.Block.BodyEmpty
import SnappyAsm.X64.Block.FastRound

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- One tag on the slow path, given what happens from the head of the loop after it. -/
theorem slow_round (fuel : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (declared offset : Nat)
    (inRoom : offset ≤ B.length) (inBound : B.length < 2 ^ 64) (within : head.length ≤ declared)
    (declaredBound : declared < 2 ^ 32) (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R))
    (enough : offset = B.length ∨ 0 < fuel)
    (again : ∀ (u : MachineData) (next rest : List UInt8) (consumed : Nat),
      bodySaved u = bodySaved s → Follows head tail next rest declared →
      advanceTag (B.drop offset) declared head = some (next, consumed) →
      BodyRegisters u p q B.length next.length declared (offset + consumed) →
      (u.dmem =⋆ Eq (B.At p) ⋆ (Eq ((next ++ rest).At q) ⋆ R)) →
      Eventually (step1 exe) (BodyPost u B next rest p q R declared
        (decodeBody (fuel - 1) (B.drop (offset + consumed)) declared next))
        ⟨u, (exe).addrOf 417⟩) :
    Eventually (step1 exe)
      (BodyPost s B head tail p q R declared (decodeBody fuel (B.drop offset) declared head))
      ⟨s, (exe).addrOf 49⟩ := by
  by_cases eof : offset = B.length
  · subst offset
    simpa only [List.drop_length] using
      body_empty fuel s B head tail p q R declared within declaredBound regs hm
  obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  have active : offset < B.length := by omega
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
    rcases post with ⟨target, memory, output⟩
    subst pc
    refine eventually_weaken _ _ _ _ ?_ (unpark_malformed u)
    rintro st ⟨pc, keep, back, same, r8, _⟩
    exact ⟨keep.trans saved, back.of_body saved, pc, (congrArg UInt64.toBitVec r8).trans output,
      tail, Follows.refl head tail declared within, same ▸ memory⟩
  | some result =>
    rcases result with ⟨next, consumed⟩
    simp only [step] at post
    rcases post with ⟨target, memory, registers⟩
    subst pc
    have bounds := advanceTag_bounds (B.drop offset) head next declared consumed step
    have follows := Follows.exact head tail next declared bounds.1 bounds.2.1 outRoom
    simp only [List.drop_drop]
    exact eventually_weaken _ _ _ _ (fun st post => BodyPost.compose saved follows post)
      (again u next _ consumed saved follows step registers memory)

/-- Every successful tag consumes input; rejected tags stop before their writes.
The input-length fuel bound proves termination for every valid owned buffer. The loop is entered
at its head, or at the slow path for the first tag. -/
theorem body_loop (fuel : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (declared offset : Nat)
    (enough : B.length - offset ≤ fuel) (inRoom : offset ≤ B.length)
    (inBound : B.length < 2 ^ 64) (within : head.length ≤ declared)
    (declaredBound : declared < 2 ^ 32) (outRoom : declared - head.length ≤ tail.length)
    (outBound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ (tagTable ⋆ R)))
    (start : Nat) (entry : start = 49 ∨ start = 417) :
    Eventually (step1 exe)
      (BodyPost s B head tail p q (tagTable ⋆ R) declared
        (decodeBody fuel (B.drop offset) declared head))
      ⟨s, (exe).addrOf start⟩ := by
  induction fuel using Nat.strongRecOn generalizing s head tail offset start with
  | ind fuel ih =>
    have again (u : MachineData) (next rest : List UInt8) (consumed : Nat)
        (follows : Follows head tail next rest declared)
        (step : advanceTag (B.drop offset) declared head = some (next, consumed))
        (registers : BodyRegisters u p q B.length next.length declared (offset + consumed))
        (memory : u.dmem =⋆ Eq (B.At p) ⋆ (Eq ((next ++ rest).At q) ⋆ (tagTable ⋆ R))) :
        0 < fuel ∧ Eventually (step1 exe) (BodyPost u B next rest p q (tagTable ⋆ R) declared
          (decodeBody (fuel - 1) (B.drop (offset + consumed)) declared next))
          ⟨u, (exe).addrOf 417⟩ := by
      have bounds := advanceTag_bounds (B.drop offset) head next declared consumed step
      simp only [List.length_drop] at bounds
      have size := follows.size
      exact ⟨by omega, ih (fuel - 1) (by omega) u next rest (offset + consumed) (by omega) (by omega)
        follows.within (by omega) (by omega) registers memory 417 (.inr rfl)⟩
    have slow (t : MachineData)
        (regs : BodyRegisters t p q B.length head.length declared offset)
        (hm : t.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ (tagTable ⋆ R))) :=
      slow_round fuel t B head tail p q (tagTable ⋆ R) declared offset inRoom inBound within
        declaredBound outRoom outBound regs hm (by omega)
        (fun u next rest consumed _ follows step registers memory =>
          (again u next rest consumed follows step registers memory).2)
    rcases entry with rfl | rfl
    · exact slow s regs hm
    refine eventually_trans _ _ _ _ (fast_round s B head tail p q R declared offset inRoom inBound
      outRoom outBound declaredBound regs hm) ?_
    rintro ⟨t, pc⟩ ⟨saved, ⟨rfl, memory, regs'⟩ | ⟨next, rest, consumed, rfl, step, follows, memory,
      registers⟩⟩
    · exact eventually_weaken _ _ _ _
        (fun st post => BodyPost.compose saved (Follows.refl head tail declared within) post)
        (slow t regs' (memory ▸ hm))
    · obtain ⟨positive, rounds⟩ := again t next rest consumed follows step registers memory
      have bounds := advanceTag_bounds (B.drop offset) head next declared consumed step
      have nonempty : (B.drop offset).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro nil
        have h := congrArg List.length nil
        simp only [List.length_nil] at h
        omega
      obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
      rw [decodeBody_advance fuel (B.drop offset) head declared nonempty]
      simp only [step, List.drop_drop]
      exact eventually_weaken _ _ _ _ (fun st post => BodyPost.compose saved follows post) rounds

end
end SnappyAsm.X64.Block
