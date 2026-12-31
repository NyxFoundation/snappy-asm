import SnappyAsm.Spec.Block.Advance
import SnappyAsm.Spec.Block.Copy

namespace SnappyAsm.Spec.Block

/-- After `next` replaces `head`, the bytes `rest` behind it are those of `tail` from the declared
length on. Between the two, inside the declared length, nothing is said about them. -/
structure Follows (head tail next rest : List UInt8) (declared : Nat) : Prop where
  grow : head.length ≤ next.length
  within : next.length ≤ declared
  size : next.length + rest.length = head.length + tail.length
  beyond : rest.drop (declared - next.length) = tail.drop (declared - head.length)

theorem Follows.refl (head tail : List UInt8) (declared : Nat) (within : head.length ≤ declared) :
    Follows head tail head tail declared := ⟨Nat.le_refl _, within, rfl, rfl⟩

theorem Follows.trans {head tail next rest last end' : List UInt8} {declared : Nat}
    (first : Follows head tail next rest declared) (second : Follows next rest last end' declared) :
    Follows head tail last end' declared :=
  ⟨Nat.le_trans first.grow second.grow, second.within, second.size.trans first.size,
    second.beyond.trans first.beyond⟩

/-- The exact step leaves every byte behind the output. -/
theorem Follows.exact (head tail next : List UInt8) (declared : Nat)
    (grow : head.length ≤ next.length) (within : next.length ≤ declared)
    (room : declared - head.length ≤ tail.length) :
    Follows head tail next (tail.drop (next.length - head.length)) declared := by
  refine ⟨grow, within, ?_, ?_⟩
  · simp only [List.length_drop]; omega
  · rw [List.drop_drop]; congr 1; omega

/-- A run longer than the tag, inside the declared length. -/
theorem Follows.run (head tail data : List UInt8) (declared count done : Nat)
    (short : count ≤ done) (sized : done ≤ data.length) (within : head.length + done ≤ declared)
    (room : declared - head.length ≤ tail.length) :
    Follows head tail (head ++ data.take count)
      ((data.take done).drop count ++ tail.drop done) declared := by
  have taken : (data.take count).length = count := by simp only [List.length_take]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · simp only [List.length_append, taken]; omega
  · simp only [List.length_append, List.length_drop, List.length_take]; omega
  · rw [List.length_append, taken, List.drop_append,
      List.drop_eq_nil_of_le (by simp only [List.length_drop, List.length_take]; omega),
      List.nil_append, List.drop_drop]
    simp only [List.length_drop, List.length_take]
    congr 1
    omega

theorem run_split (head data tail : List UInt8) (count done : Nat) (short : count ≤ done) :
    head ++ data.take done ++ tail.drop done =
      head ++ data.take count ++ ((data.take done).drop count ++ tail.drop done) := by
  have whole : data.take done = data.take count ++ (data.take done).drop count := by
    rw [show data.take count = (data.take done).take count by
      rw [List.take_take, Nat.min_eq_left short], List.take_append_drop]
  rw [List.append_assoc head (data.take count), ← List.append_assoc (data.take count), ← whole,
    List.append_assoc]

/-- A short literal, from its parsed tag. -/
theorem advance_literal (input output : List UInt8) (declared length consumed : Nat)
    (parsed : readTag input = some ⟨true, length, 0, consumed⟩)
    (space : output.length + length ≤ declared) (room : consumed + length ≤ input.length) :
    advanceTag input declared output =
      some (output ++ (input.drop consumed).take length, consumed + length) := by
  have fits : ¬ output.length + length > declared := by omega
  have enough : ¬ length > input.length - consumed := by omega
  simp [advanceTag, parsed, expandTag, fits, enough]

theorem advance_copy (input output : List UInt8) (declared length offset consumed : Nat)
    (parsed : readTag input = some ⟨false, length, offset, consumed⟩)
    (space : output.length + length ≤ declared) (valid : 0 < offset ∧ offset ≤ output.length) :
    advanceTag input declared output =
      some (copyBack length output offset valid, consumed) := by
  have fits : ¬ output.length + length > declared := by omega
  simp [advanceTag, parsed, expandTag, fits, valid]

end SnappyAsm.Spec.Block
