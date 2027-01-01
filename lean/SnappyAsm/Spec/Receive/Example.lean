import SnappyAsm.Spec.Receive.Contract

/-! # A message that exists

`abcabcabcabcxyz` in a compressed frame, a frame to skip and an uncompressed frame, so that the
theorems about messages are about something. -/

namespace SnappyAsm.Spec.Receive.Example

def text : List UInt8 := [97, 98, 99, 97, 98, 99, 97, 98, 99, 97, 98, 99, 120, 121, 122]

def frames : Frames :=
  [(⟨255, magic⟩, []),
   (⟨0, [0, 13, 101, 70, 12, 8, 97, 98, 99, 34, 3, 0]⟩, text.take 12),
   (⟨128, [1, 2]⟩, []),
   (⟨1, [30, 53, 141, 115, 120, 121, 122]⟩, text.drop 12)]

def wire : List UInt8 :=
  [15, 255, 6, 0, 0, 115, 78, 97, 80, 112, 89, 0, 12, 0, 0, 0, 13, 101, 70, 12, 8, 97, 98, 99, 34, 3, 0,
   128, 2, 0, 0, 1, 2, 1, 7, 0, 0, 30, 53, 141, 115, 120, 121, 122]

set_option maxRecDepth 4096 in
theorem message : Message 15 text wire := by
  refine ⟨[15], frames, by decide, ⟨by decide, by decide, ⟨15, by decide⟩, by decide, by decide⟩,
    by decide, ⟨_, rfl⟩, ?_, by decide, by decide, ?_⟩
  · intro f hf
    simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨by decide, rfl, rfl⟩
    · exact ⟨by decide, ⟨by decide, by decide, by decide +kernel⟩, 8, by decide +kernel⟩
    · exact ⟨by decide, by decide, rfl⟩
    · exact ⟨by decide, ⟨by decide, by decide, by decide +kernel⟩, by decide⟩
  · intro k pos lt
    have : k = 1 ∨ k = 2 ∨ k = 3 := by simp [frames] at lt; omega
    rcases this with rfl | rfl | rfl <;> decide

/-- It is received, and what follows it is left. -/
theorem received (rest : List UInt8) : receive 15 (wire ++ rest) = .done text rest :=
  (receive_done 15 (by decide) _ _ _).mpr ⟨wire, rfl, message⟩

/-- A caller that accepts one byte less gets nothing. -/
theorem refused (data : List UInt8) (rest : List UInt8) : receive 14 wire ≠ .done data rest := by
  intro h
  obtain ⟨wire', same, ⟨size, frames', rfl, length, fits, tail⟩⟩ := (receive_done 14 (by decide) _ _ _).mp h
  have whole : receive 15 wire = .done data rest := (receive_done 15 (by decide) _ _ _).mpr
    ⟨_, same, size, frames', rfl, length, Nat.le_succ_of_le fits, tail⟩
  have := received []
  rw [List.append_nil, whole] at this
  cases this
  exact absurd fits (by decide)

end SnappyAsm.Spec.Receive.Example
