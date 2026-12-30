import SnappyAsm.Spec.Block.Fields
import SnappyAsm.Spec.Block.Bounds

namespace SnappyAsm.Spec.Block

theorem literalFields_bounds (upper : Nat) (rest : List UInt8) (value count : Nat)
    (upperBound : upper ≤ 63) (result : literalFields upper rest = some (value, count)) :
    value < 2 ^ 32 ∧ count ≤ 4 ∧ count ≤ rest.length := by
  simp only [literalFields] at result
  split at result
  · cases result
    omega
  · split at result
    · cases result
      have len : (rest.take (upper - 59)).length = upper - 59 := by
        simp only [List.length_take]
        omega
      have bound := littleEndian_bound (rest.take (upper - 59))
      rw [len] at bound
      have scale : 256 ^ (upper - 59) ≤ 256 ^ 4 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨by omega, by omega, by omega⟩
    · contradiction

end SnappyAsm.Spec.Block
