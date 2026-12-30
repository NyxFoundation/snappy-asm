import SnappyAsm.Spec.Block.Fields

namespace SnappyAsm.Spec.Block

/-- Copy length, offset and number of following field bytes consumed. -/
def copyTagFields (kind upper : Nat) (rest : List UInt8) : Option (Nat × Nat × Nat) :=
  let width := if kind = 1 then 1 else if kind = 2 then 2 else 4
  if width ≤ rest.length then
    some (if kind = 1 then upper % 8 + 4 else upper + 1,
      littleEndian (rest.take width) + (if kind = 1 then upper / 8 * 256 else 0), width)
  else none

theorem readTag_copy (byte : UInt8) (rest : List UInt8) (kind : byte.toNat % 4 ≠ 0) :
    readTag (byte :: rest) = (copyTagFields (byte.toNat % 4) (byte.toNat / 4) rest).map
      (fun (length, offset, consumed) => ⟨false, length, offset, consumed + 1⟩) := by
  by_cases one : byte.toNat % 4 = 1 <;>
    by_cases two : byte.toNat % 4 = 2 <;>
    simp [readTag, copyTagFields, kind, one, two, Nat.div_div_eq_div_mul, Nat.add_comm]


end SnappyAsm.Spec.Block
