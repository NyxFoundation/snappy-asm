import SnappyAsm.X64.Block.Length.Program

namespace SnappyAsm.X64.Block.Length

open Kraken.X64

/-- A syntactic certificate for reusing the exact preamble instruction block
inside a larger Program. Public final theorems instantiate every field. -/
class CoreLayout (P : Program) : Prop where
  entry : ∃ name, P[0]? = some (.label name)
  code : ∀ i, 1 ≤ i → i < 28 → P[i]? = program[i]?
  loopLabel : P.findIdx? (·.isLabel (label "loop")) = some 8
  byteLabel : P.findIdx? (·.isLabel (label "byte")) = some 17
  lastLabel : P.findIdx? (·.isLabel (label "last")) = some 25
  errorLabel : P.findIdx? (·.isLabel (label "malformed")) = some 34

instance : CoreLayout program where
  entry := ⟨symbol, rfl⟩
  code := by intros; rfl
  loopLabel := by rfl
  byteLabel := by rfl
  lastLabel := by rfl
  errorLabel := by rfl

end SnappyAsm.X64.Block.Length
