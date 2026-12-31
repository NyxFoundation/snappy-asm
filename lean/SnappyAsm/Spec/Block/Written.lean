import SnappyAsm.Spec.Block.BodyBounds

namespace SnappyAsm.Spec.Block

/-- How much of the output a decode may write: nothing before the header and the capacity are
accepted, and the declared length after that. -/
def writable (input : List UInt8) (capacity : Nat) : Nat :=
  match Length.decode input with
  | .error _ => 0
  | .ok header => if header.value > capacity then 0 else header.value

/-- The output buffer after a decode. It starts with the bytes of the completed tags, and no byte
from the declared length on has changed. Between the two, a rejected block leaves the bytes
unspecified, so a caller must discard them; after success there is nothing between the two
(`DecodedOutput.exact`). -/
structure DecodedOutput (input : List UInt8) (capacity : Nat) (initial final : List UInt8) :
    Prop where
  size : final.length = initial.length
  produced : final.take (decode input capacity).output.length = (decode input capacity).output
  beyond : final.drop (writable input capacity) = initial.drop (writable input capacity)

theorem body_ok_length (fuel : Nat) (input output : List UInt8) (declared : Nat)
    (ok : (decodeBody fuel input declared output).1 = .ok) :
    (decodeBody fuel input declared output).2.length = declared := by
  induction fuel generalizing input output with
  | zero =>
    simp only [decodeBody] at ok ⊢
    split at ok
    · rename_i empty
      simp only [empty, ↓reduceIte]
      by_cases full : output.length = declared
      · exact full
      · simp [full] at ok
    · simp at ok
  | succ fuel ih =>
    by_cases empty : input.isEmpty = true
    · simp only [decodeBody, empty, ↓reduceIte] at ok ⊢
      by_cases full : output.length = declared
      · exact full
      · simp [full] at ok
    · have nonempty : input.isEmpty = false := by cases h : input.isEmpty <;> simp_all
      rw [decodeBody_advance fuel input output declared nonempty] at ok ⊢
      cases step : advanceTag input declared output with
      | none => simp [step] at ok
      | some result =>
        simp only [step] at ok ⊢
        exact ih _ _ ok

/-- Success determines every byte of the buffer. -/
theorem DecodedOutput.exact {input initial final : List UInt8} {capacity : Nat}
    (h : DecodedOutput input capacity initial final) (ok : (decode input capacity).status = .ok) :
    final = outputBuffer (decode input capacity) initial := by
  have full : writable input capacity = (decode input capacity).output.length := by
    unfold writable
    unfold decode at ok ⊢
    cases decoded : Length.decode input with
    | error error => rfl
    | ok header =>
      simp only [decoded] at ok ⊢
      by_cases big : header.value > capacity
      · simp only [big, ↓reduceIte]; rfl
      · simp only [big, ↓reduceIte] at ok ⊢
        exact (body_ok_length _ _ _ _ ok).symm
  have beyond := h.beyond
  rw [full] at beyond
  rw [outputBuffer, ← beyond]
  conv => lhs; rw [← List.take_append_drop (decode input capacity).output.length final, h.produced]

/-- Nothing is written before the header and the capacity are accepted. -/
theorem DecodedOutput.untouched (input initial : List UInt8) (capacity : Nat)
    (none : (decode input capacity).output = []) : DecodedOutput input capacity initial initial :=
  ⟨rfl, by rw [none]; rfl, rfl⟩

end SnappyAsm.Spec.Block
