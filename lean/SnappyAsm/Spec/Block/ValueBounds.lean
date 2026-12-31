import SnappyAsm.Spec.Block.Bounds

namespace SnappyAsm.Spec.Block

theorem littleEndian_take_bound (rest : List UInt8) (count : Nat) (bound : count ≤ 4) :
    littleEndian (rest.take count) < 2 ^ 32 := by
  have h := littleEndian_bound (rest.take count)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 256)
    (show (rest.take count).length ≤ 4 by simp only [List.length_take]; omega)
  exact Nat.lt_of_lt_of_le h hp

theorem tag_value_bounds (input : List UInt8) (tag : Tag) (h : readTag input = some tag) :
    tag.length ≤ 2 ^ 32 ∧ tag.offset < 2 ^ 32 := by
  cases input with
  | nil => simp [readTag] at h
  | cons byte rest =>
    have byteBound := byte.toNat_lt
    simp only [readTag] at h
    split at h
    · split at h
      · cases h; simp; omega
      · split at h
        · have field := littleEndian_take_bound rest (byte.toNat / 4 - 59) (by omega)
          cases h; simp only; omega
        · contradiction
    · by_cases one : byte.toNat % 4 = 1
      · simp [one] at h
        obtain ⟨room, rfl⟩ := h
        have field := littleEndian_bound (rest.take 1)
        have hp := Nat.pow_le_pow_right (by decide : 0 < 256)
          (show (rest.take 1).length ≤ 1 by simp only [List.length_take]; omega)
        simp only; omega
      · by_cases two : byte.toNat % 4 = 2
        · simp [two] at h
          obtain ⟨room, rfl⟩ := h
          have field := littleEndian_take_bound rest 2 (by decide)
          simp only; omega
        · simp [one, two] at h
          obtain ⟨room, rfl⟩ := h
          have field := littleEndian_take_bound rest 4 (by decide)
          simp only; omega

end SnappyAsm.Spec.Block
