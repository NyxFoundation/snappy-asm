import SnappyAsm.Spec.Block.Bounds

namespace SnappyAsm.Spec.Block

/-- Apply an already-parsed tag. The count excludes the tag's own fields. -/
def expandTag (tag : Tag) (rest : List UInt8) (declared : Nat)
    (output : List UInt8) : Option (List UInt8 × Nat) :=
  if output.length + tag.length > declared then none
  else if tag.literal then
    if tag.length > rest.length then none
    else some (output ++ rest.take tag.length, tag.length)
  else if valid : 0 < tag.offset ∧ tag.offset ≤ output.length then
    some (copyBack tag.length output tag.offset valid, 0)
  else none

theorem decodeBody_step (fuel : Nat) (input output : List UInt8) (declared : Nat)
    (nonempty : input.isEmpty = false) (tag : Tag) (parsed : readTag input = some tag) :
    decodeBody (fuel + 1) input declared output =
      match expandTag tag (input.drop tag.consumed) declared output with
      | none => (.malformed, output)
      | some (next, consumed) =>
        decodeBody fuel (input.drop (tag.consumed + consumed)) declared next := by
  simp only [decodeBody, nonempty, Bool.false_eq_true, ↓reduceIte, parsed, expandTag]
  split
  · rfl
  · split
    · split
      · rfl
      · simp only [List.drop_drop]
    · split
      · simp only [Nat.add_zero]
      · rfl

theorem expandTag_lengths (tag : Tag) (rest output next : List UInt8)
    (declared consumed : Nat) (h : expandTag tag rest declared output = some (next, consumed)) :
    next.length = output.length + tag.length ∧ next.length ≤ declared ∧ consumed ≤ rest.length := by
  simp only [expandTag] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · cases h
        simp only [List.length_append, List.length_take]; omega
    · split at h
      · cases h
        rw [copyBack_length]; omega
      · contradiction

end SnappyAsm.Spec.Block
