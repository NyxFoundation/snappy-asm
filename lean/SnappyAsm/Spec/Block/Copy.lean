import SnappyAsm.Spec.Block.Bounds

namespace SnappyAsm.Spec.Block

theorem copyBack_add (a b : Nat) (output : List UInt8) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) :
    copyBack (a + b) output offset valid =
      copyBack b (copyBack a output offset valid) offset
        (by rw [copyBack_length]; omega) := by
  induction a generalizing output with
  | zero => simp only [Nat.zero_add, copyBack]
  | succ a ih =>
    simp only [Nat.succ_add, copyBack]
    exact ih _ _

theorem copyBack_succ_right (count : Nat) (output : List UInt8) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) :
    copyBack (count + 1) output offset valid =
      let copied := copyBack count output offset valid
      copied ++ [copied[copied.length - offset]'(by rw [copyBack_length]; omega)] := by
  rw [copyBack_add]
  rfl

def copyPattern (output : List UInt8) (offset count : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) : List UInt8 :=
  List.ofFn fun i : Fin count =>
    output[output.length - offset + i.val % offset]'(by
      have := Nat.mod_lt i.val valid.1
      omega)

theorem copyPattern_succ (output : List UInt8) (offset count : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) :
    copyPattern output offset (count + 1) valid = copyPattern output offset count valid ++
      [output[output.length - offset + count % offset]'(by
        have := Nat.mod_lt count valid.1
        omega)] := by
  unfold copyPattern
  rw [List.ofFn_succ_last]
  rfl

/-- The sequential overlap semantics is exactly repetition of the last offset
bytes of the original prefix. This also covers count greater than offset. -/
theorem copyBack_pattern (count : Nat) (output : List UInt8) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) :
    copyBack count output offset valid = output ++ copyPattern output offset count valid := by
  induction count with
  | zero => simp [copyBack, copyPattern]
  | succ count ih =>
    simp only [copyBack_succ_right, ih, copyPattern_succ, List.append_assoc]
    congr 2
    have plen : (copyPattern output offset count valid).length = count := List.length_ofFn
    by_cases before : count < offset
    · have idx : (output ++ copyPattern output offset count valid).length - offset =
          output.length - offset + count := by simp only [List.length_append, plen]; omega
      simp only [idx, Nat.mod_eq_of_lt before]
      rw [List.getElem_append_left (by omega)]
    · have idx : (output ++ copyPattern output offset count valid).length - offset =
          output.length + (count - offset) := by simp only [List.length_append, plen]; omega
      simp only [idx]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, copyPattern, List.getElem_ofFn]
      simp only [← Nat.mod_eq_sub_mod (by omega : offset ≤ count)]

end SnappyAsm.Spec.Block
