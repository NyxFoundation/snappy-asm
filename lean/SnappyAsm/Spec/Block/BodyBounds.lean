import SnappyAsm.Spec.Block.Advance

namespace SnappyAsm.Spec.Block

theorem decodeBody_empty (fuel declared : Nat) (output : List UInt8) :
    decodeBody fuel [] declared output =
      (if output.length = declared then .ok else .malformed, output) := by
  cases fuel <;> rfl

theorem body_output_growth (fuel : Nat) (input output : List UInt8) (declared : Nat) :
    output.length ≤ (decodeBody fuel input declared output).2.length := by
  induction fuel generalizing input output with
  | zero => simp [decodeBody]; split <;> exact Nat.le_refl _
  | succ fuel ih =>
    by_cases empty : input.isEmpty = true
    · simp only [decodeBody, empty, ↓reduceIte]; exact Nat.le_refl _
    · have nonempty : input.isEmpty = false := by cases h : input.isEmpty <;> simp_all
      rw [decodeBody_advance fuel input output declared nonempty]
      cases step : advanceTag input declared output with
      | none => exact Nat.le_refl _
      | some result =>
        rcases result with ⟨next, consumed⟩
        exact Nat.le_trans (advanceTag_bounds input output next declared consumed step).1
          (ih (input.drop consumed) next)

theorem body_status (fuel : Nat) (input output : List UInt8) (declared : Nat) :
    (decodeBody fuel input declared output).1 = .ok ∨
      (decodeBody fuel input declared output).1 = .malformed := by
  induction fuel generalizing input output with
  | zero => simp [decodeBody]; split <;> simp <;> omega
  | succ fuel ih =>
    by_cases empty : input.isEmpty = true
    · simp only [decodeBody, empty, ↓reduceIte]; split <;> simp
    · have nonempty : input.isEmpty = false := by cases h : input.isEmpty <;> simp_all
      rw [decodeBody_advance fuel input output declared nonempty]
      cases step : advanceTag input declared output with
      | none => exact Or.inr rfl
      | some result => exact ih (input.drop result.2) result.1

end SnappyAsm.Spec.Block
