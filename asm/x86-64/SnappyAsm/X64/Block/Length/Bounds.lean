import SnappyAsm.X64.Block.Length.Model
import SnappyAsm.X64.Block.Length.VarintArithmetic

namespace SnappyAsm.X64.Block.Length

open Kraken.X64

open SnappyAsm.Spec.Block.Length
open SnappyAsm.Spec.Block.Length

theorem decoded_consumed_bound (fuel index value : Nat) (B : List UInt8) (r : Decoded)
    (h : decodeLoop fuel index value B = .ok r) :
    index < r.consumed ∧ r.consumed ≤ index + fuel ∧ r.consumed ≤ index + B.length := by
  induction fuel generalizing index value B with
  | zero => simp [decodeLoop] at h
  | succ fuel ih =>
    cases B with
    | nil => simp [decodeLoop] at h
    | cons byte rest =>
      simp only [decodeLoop] at h
      split at h
      · contradiction
      · split at h
        · cases h; simp
        · have hr := ih (index + 1) _ rest h
          simp only [List.length_cons]
          omega

/-- Successful ABI values are exact u32 values and counts, not merely modular projections. -/
theorem result_bounds (B : List UInt8) (value count : Nat) (h : result B = (0, value, count)) :
    value < 2 ^ 32 ∧ 1 ≤ count ∧ count ≤ 5 ∧ count ≤ B.length := by
  unfold result at h
  split at h
  · simp at h
  · rename_i r hr
    cases h
    have hv := decoded_value_bound 5 0 0 B r (by decide) rfl (by decide) hr
    have hc := decoded_consumed_bound 5 0 0 B r hr
    exact ⟨hv, by omega, by omega, by omega⟩

end SnappyAsm.X64.Block.Length
