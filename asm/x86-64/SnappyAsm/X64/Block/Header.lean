import SnappyAsm.X64.Block.Program
import SnappyAsm.X64.Block.Length.Correctness
import SnappyAsm.X64.Block.Length.Bounds

namespace SnappyAsm.X64.Block

open Kraken.X64

instance : Length.CoreLayout program where
  entry := ⟨symbol, rfl⟩
  code := by
    intro i hi hu
    have checked : ∀ j : Fin 28, 1 ≤ j.val → program[j.val]? = Length.program[j.val]? := by
      decide
    exact checked ⟨i, hu⟩ hi
  loopLabel := by rfl
  byteLabel := by rfl
  lastLabel := by rfl
  errorLabel := by rfl

end SnappyAsm.X64.Block
