import SnappyAsm.X64.Block.BackrefState

namespace SnappyAsm.X64.Block

open Kraken.X64
open SnappyAsm.Spec.Block

/-- Two writes whose union is exactly the requested range may overlap. -/
theorem overlap_writes (head tail data : List UInt8) (width : Nat)
    (small : width ≤ data.length) (cover : data.length ≤ 2 * width)
    (room : data.length ≤ tail.length) :
    replaceSlice (replaceSlice (head ++ tail) (data.take width) head.length)
        (data.drop (data.length - width)) (head.length + (data.length - width)) =
      head ++ data ++ tail.drop data.length := by
  have first : (data.take width).length = width := by simp; omega
  have last : (data.drop (data.length - width)).length = width := by simp; omega
  rw [replaceSlice_append head tail _ (by simp only [List.length_take]; omega)]
  unfold replaceSlice
  rw [List.take_append_of_le_length (by simp only [List.length_append, first]; omega)]
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.take_take, Nat.min_eq_left (by omega)]
  rw [last, List.drop_append, List.drop_eq_nil_of_le (as := head ++ data.take width)
    (by simp only [List.length_append, first]; omega), List.nil_append]
  simp only [List.length_append, first]
  have dropIndex : head.length + (data.length - width) + width -
      (head.length + width) = data.length - width := by omega
  rw [dropIndex, List.drop_drop, Nat.add_sub_cancel' small, List.append_assoc,
    ← List.append_assoc (data.take (data.length - width)),
    List.take_append_drop, ← List.append_assoc]

theorem copyPattern_take (head : List UInt8) (offset count width : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (small : width ≤ count) :
    (copyPattern head offset count valid).take width = copyPattern head offset width valid := by
  apply List.ext_getElem
  · simp only [List.length_take, copyPattern, List.length_ofFn]; omega
  · intro i hi hj
    simp only [List.getElem_take, copyPattern, List.getElem_ofFn]

/-- The short copy's second read may overlap its first write. Its bytes are
still the suffix of the sequential specification, because the offset is at
least one word. -/
theorem overlap_source (head : List UInt8) (offset count width : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (wide : width ≤ offset)
    (small : width ≤ count) (cover : count ≤ 2 * width) :
    ((copyBack width head offset valid).drop
        (head.length + (count - width) - offset)).take width =
      (copyPattern head offset count valid).drop (count - width) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, copyBack_length, copyPattern, List.length_ofFn]
    omega
  · intro i hi hj
    have ilt : i < width := by
      simp only [List.length_take, List.length_drop, copyBack_length] at hi
      omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [copyBack_suffix width head offset _ valid (by omega) (by omega)]
    simp only [copyPattern, List.getElem_ofFn]
    have index : head.length + (count - width) - offset + i - (head.length - offset) =
        count - width + i := by omega
    simp only [index]

end SnappyAsm.X64.Block
