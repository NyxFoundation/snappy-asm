module

public import Kraken.ToBytes
import Init.Data.List.Nat.Sum

@[expose] public section
namespace SnappyAsm.Spec.Block

/-- What a tag byte says by itself: the length, the part of the offset it holds, and which of the
bytes after it belong to the offset. A short literal gets offset sixteen, so that it passes the
check for a copy at least sixteen bytes back; a tag with length zero is left to the slow path. -/
structure TagFields where
  length : Nat
  base : Nat
  mask : Nat

def tagFields (tag : Nat) : TagFields :=
  if tag % 4 = 0 then (if tag / 4 < 60 then ⟨tag / 4 + 1, 16, 0⟩ else ⟨0, 0, 0⟩)
  else if tag % 4 = 1 then ⟨tag / 4 % 8 + 4, tag / 32 * 256, 255⟩
  else if tag % 4 = 2 then ⟨tag / 4 + 1, 0, 65535⟩
  else ⟨0, 0, 0⟩

def tagEntry (tag : Nat) : BitVec 64 :=
  let fields := tagFields tag
  .ofNat 64 (fields.base + fields.length * 2 ^ 16 + fields.mask * 2 ^ 32)

def tagTableBytes : List UInt8 :=
  (List.range 256).flatMap fun tag => Int.toBytes 8 (tagEntry tag).toInt

theorem tagTableBytes_length : tagTableBytes.length = 2048 := by
  simp only [tagTableBytes, List.length_flatMap,
    Int.toBytes_length, List.length_range, List.map_const', List.sum_replicate_nat]

end SnappyAsm.Spec.Block
