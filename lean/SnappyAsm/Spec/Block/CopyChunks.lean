import SnappyAsm.Spec.Block.Copy

namespace SnappyAsm.Spec.Block

/-- A load wholly inside the produced prefix equals sequential byte copying. -/
theorem copyBack_chunk (count : Nat) (output : List UInt8) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) (small : count ≤ offset) :
    copyBack count output offset valid =
      output ++ (output.drop (output.length - offset)).take count := by
  rw [copyBack_pattern]
  congr 1
  apply List.ext_getElem
  · simp only [copyPattern, List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro i hi hi'
    simp only [copyPattern, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    have bound : i < count := by simpa only [copyPattern, List.length_ofFn] using hi
    simp only [Nat.mod_eq_of_lt (by omega : i < offset)]

/-- Any byte in the periodic suffix, including the original seed period. -/
theorem copyBack_suffix (count : Nat) (output : List UInt8) (offset index : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length)
    (start : output.length - offset ≤ index) (stop : index < output.length + count) :
    (copyBack count output offset valid)[index]'(by rw [copyBack_length]; exact stop) =
      output[output.length - offset + (index - (output.length - offset)) % offset]'(by
        have := Nat.mod_lt (index - (output.length - offset)) valid.1
        omega) := by
  simp only [copyBack_pattern]
  by_cases old : index < output.length
  · rw [List.getElem_append_left old]
    have small : index - (output.length - offset) < offset := by omega
    simp only [Nat.mod_eq_of_lt small, Nat.add_sub_of_le start]
  · rw [List.getElem_append_right (by omega)]
    simp only [copyPattern, List.getElem_ofFn]
    have shift : index - (output.length - offset) = index - output.length + offset := by omega
    simp only [shift, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

/-- Offset one is a byte fill, including counts greater than one word. -/
theorem copyBack_one (count : Nat) (output : List UInt8) (valid : 0 < output.length) :
    copyBack count output 1 (by omega) =
      output ++ List.replicate count output[output.length - 1] := by
  rw [copyBack_pattern]
  congr 1
  apply List.ext_getElem
  · simp [copyPattern]
  · intro i hi hi'
    simp only [copyPattern, List.getElem_ofFn, Nat.mod_one, Nat.add_zero,
      List.getElem_replicate]

end SnappyAsm.Spec.Block
