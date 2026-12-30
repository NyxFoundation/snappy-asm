import SnappyAsm.Spec.Block.Tag

namespace SnappyAsm.Spec.Block

/-- Literal length-minus-one and number of following field bytes consumed. -/
def literalFields (upper : Nat) (rest : List UInt8) : Option (Nat × Nat) :=
  if upper < 60 then some (upper, 0)
  else if upper - 59 ≤ rest.length then
    some (littleEndian (rest.take (upper - 59)), upper - 59)
  else none

theorem readTag_literal (byte : UInt8) (rest : List UInt8) (kind : byte.toNat % 4 = 0) :
    readTag (byte :: rest) = (literalFields (byte.toNat / 4) rest).map
      (fun (value, consumed) => ⟨true, value + 1, 0, consumed + 1⟩) := by
  simp only [readTag, literalFields, kind, ↓reduceIte]
  split
  · rfl
  · split
    · simp only [Option.map_some, Nat.add_comm]
    · rfl

end SnappyAsm.Spec.Block
