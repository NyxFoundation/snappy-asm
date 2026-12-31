import SnappyAsm.Spec.Block.CopyChunks
import Init.Data.Nat.Dvd

namespace SnappyAsm.Spec.Block

/-- Once enough seed bytes exist, any multiple of the original offset describes
the same infinite periodic suffix. This justifies the short-offset word path. -/
theorem copyBack_period (a b : Nat) (output : List UInt8) (offset period : Nat)
    (valid : 0 < offset ∧ offset ≤ output.length) (positive : 0 < period)
    (multiple : offset ∣ period) (seeded : period ≤ a + offset) :
    copyBack b (copyBack a output offset valid) period
        (by rw [copyBack_length]; omega) =
      copyBack (a + b) output offset valid := by
  rw [copyBack_add]
  simp only [copyBack_pattern b]
  congr 1
  unfold copyPattern
  apply congrArg List.ofFn
  funext i
  have length := copyBack_length a output offset valid
  have ip := Nat.mod_lt i.val positive
  have io := Nat.mod_lt i.val valid.1
  have leftIndex : (copyBack a output offset valid).length - period + i.val % period =
      output.length + a - period + i.val % period := by rw [length]
  have rightIndex : (copyBack a output offset valid).length - offset + i.val % offset =
      output.length + a - offset + i.val % offset := by rw [length]
  rw [copyBack_suffix a output offset _ valid (by omega) (by omega),
    copyBack_suffix a output offset _ valid (by omega) (by omega)]
  have lsub : (copyBack a output offset valid).length - period + i.val % period -
      (output.length - offset) = a + offset - period + i.val % period := by omega
  have rsub : (copyBack a output offset valid).length - offset + i.val % offset -
      (output.length - offset) = a + i.val % offset := by omega
  have remainder : (a + offset - period) % offset = a % offset := by
    have h := Nat.add_mod (a + offset - period) period offset
    rw [Nat.sub_add_cancel seeded, Nat.add_mod_right,
      Nat.mod_eq_zero_of_dvd multiple, Nat.add_zero, Nat.mod_mod] at h
    exact h.symm
  simp only [lsub, rsub, Nat.add_mod, remainder, Nat.mod_mod_of_dvd _ multiple, Nat.mod_mod]

end SnappyAsm.Spec.Block
