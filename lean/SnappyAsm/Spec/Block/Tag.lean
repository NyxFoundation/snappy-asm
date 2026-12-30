import SnappyAsm.Spec.Block.Length

namespace SnappyAsm.Spec.Block

def littleEndian : List UInt8 → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * littleEndian rest

structure Tag where
  literal : Bool
  length : Nat
  offset : Nat
  consumed : Nat
  deriving DecidableEq, BEq, Repr

/-- Parse only the tag and its length/offset fields. Literal payload validation
belongs to the block loop, before any bytes from that tag are written. -/
def readTag : List UInt8 → Option Tag
  | [] => none
  | byte :: rest =>
    let kind := byte.toNat % 4
    let upper := byte.toNat / 4
    if kind = 0 then
      if upper < 60 then some ⟨true, upper + 1, 0, 1⟩
      else
        let width := upper - 59
        if width ≤ rest.length then
          some ⟨true, littleEndian (rest.take width) + 1, 0, 1 + width⟩
        else none
    else
      let width := if kind = 1 then 1 else if kind = 2 then 2 else 4
      if width ≤ rest.length then
        let length := if kind = 1 then (upper % 8) + 4 else upper + 1
        let offset := littleEndian (rest.take width) +
          (if kind = 1 then (byte.toNat / 32) * 256 else 0)
        some ⟨false, length, offset, 1 + width⟩
      else none

example : readTag [0] = some ⟨true, 1, 0, 1⟩ := by rfl
example : readTag [240, 0] = some ⟨true, 1, 0, 2⟩ := by rfl
example : readTag [252, 255, 255, 255, 255] =
    some ⟨true, 4294967296, 0, 5⟩ := by rfl
example : readTag [1, 1] = some ⟨false, 4, 1, 2⟩ := by rfl
example : readTag [14, 1, 0] = some ⟨false, 4, 1, 3⟩ := by rfl
example : readTag [15, 1, 0, 0, 0] = some ⟨false, 4, 1, 5⟩ := by rfl

end SnappyAsm.Spec.Block
