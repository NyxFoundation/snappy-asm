import SnappyAsm.Spec.Block.Decode

namespace SnappyAsm.Spec.Block

theorem tag_bounds (input : List UInt8) (tag : Tag) (h : readTag input = some tag) :
    0 < tag.length ∧ 0 < tag.consumed ∧ tag.consumed ≤ input.length ∧ tag.consumed ≤ 5 := by
  cases input with
  | nil => simp [readTag] at h
  | cons byte rest =>
    have byte_bound := byte.toNat_lt
    simp only [readTag] at h
    split at h
    · split at h
      · cases h
        simp
      · split at h
        · cases h
          simp only [List.length_cons]
          omega
        · contradiction
    · by_cases one : byte.toNat % 4 = 1
      · simp [one] at h
        obtain ⟨room, rfl⟩ := h
        simp; omega
      · by_cases two : byte.toNat % 4 = 2
        · simp [two] at h
          obtain ⟨room, rfl⟩ := h
          simp; omega
        · simp [one, two] at h
          obtain ⟨room, rfl⟩ := h
          simp; omega

theorem littleEndian_bound (bytes : List UInt8) : littleEndian bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons byte rest ih =>
    have hb := byte.toNat_lt
    have hm := Nat.mul_le_mul_left 256 (show littleEndian rest + 1 ≤ 256 ^ rest.length by omega)
    simp only [littleEndian, List.length_cons, Nat.pow_succ]
    omega

theorem copyBack_length (count : Nat) (output : List UInt8) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) :
    (copyBack count output offset valid).length = output.length + count := by
  induction count generalizing output with
  | zero => rfl
  | succ count ih =>
    simp only [copyBack, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem copyBack_prefix (count : Nat) (output : List UInt8) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) :
    (copyBack count output offset valid).take output.length = output := by
  induction count generalizing output with
  | zero => simp [copyBack]
  | succ count ih =>
    simp only [copyBack]
    have next := ih (output ++ [output[output.length - offset]]) (by simp; omega)
    have cropped := congrArg (List.take output.length) next
    simp only [List.take_take, List.length_append, List.length_cons, List.length_nil,
      Nat.min_eq_left (by omega : output.length ≤ output.length + 1),
      List.take_left] at cropped
    exact cropped

theorem body_output_bound (fuel : Nat) (input output : List UInt8) (declared : Nat)
    (h : output.length ≤ declared) :
    (decodeBody fuel input declared output).2.length ≤ declared := by
  induction fuel generalizing input output with
  | zero => simp [decodeBody]; split <;> exact h
  | succ fuel ih =>
    simp only [decodeBody]
    split
    · exact h
    · split
      · exact h
      · rename_i tag _
        split
        · exact h
        · rename_i space
          split
          · split
            · exact h
            · apply ih
              simp only [List.length_append, List.length_take]
              omega
          · split
            · apply ih
              rw [copyBack_length]
              omega
            · exact h

end SnappyAsm.Spec.Block
