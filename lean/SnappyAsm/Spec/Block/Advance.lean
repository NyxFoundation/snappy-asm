import SnappyAsm.Spec.Block.Expand

namespace SnappyAsm.Spec.Block

/-- One complete tag, or rejection before that tag changes output. -/
def advanceTag (input : List UInt8) (declared : Nat) (output : List UInt8) :
    Option (List UInt8 × Nat) :=
  (readTag input).bind fun tag =>
    (expandTag tag (input.drop tag.consumed) declared output).map
      (fun (next, consumed) => (next, tag.consumed + consumed))

theorem decodeBody_advance (fuel : Nat) (input output : List UInt8) (declared : Nat)
    (nonempty : input.isEmpty = false) :
    decodeBody (fuel + 1) input declared output =
      match advanceTag input declared output with
      | none => (.malformed, output)
      | some (next, consumed) => decodeBody fuel (input.drop consumed) declared next := by
  cases parsed : readTag input with
  | none => simp only [decodeBody, nonempty, Bool.false_eq_true, ↓reduceIte, parsed,
      advanceTag, Option.bind_none]
  | some tag =>
    rw [decodeBody_step fuel input output declared nonempty tag parsed]
    simp only [advanceTag, parsed, Option.bind_some]
    cases expanded : expandTag tag (input.drop tag.consumed) declared output <;> rfl

theorem advanceTag_bounds (input output next : List UInt8) (declared consumed : Nat)
    (h : advanceTag input declared output = some (next, consumed)) :
    output.length ≤ next.length ∧ next.length ≤ declared ∧ 0 < consumed ∧ consumed ≤ input.length := by
  cases parsed : readTag input with
  | none => simp [advanceTag, parsed] at h
  | some tag =>
    simp only [advanceTag, parsed, Option.bind_some] at h
    cases expanded : expandTag tag (input.drop tag.consumed) declared output with
    | none => simp [expanded] at h
    | some result =>
      rcases result with ⟨bytes, count⟩
      simp only [expanded, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have lengths := expandTag_lengths tag (input.drop tag.consumed) output bytes declared count expanded
      have bounds := tag_bounds input tag parsed
      simp only [List.length_drop] at lengths
      omega

end SnappyAsm.Spec.Block
