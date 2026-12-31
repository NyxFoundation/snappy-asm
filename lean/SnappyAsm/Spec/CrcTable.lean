module

public import SnappyAsm.Spec.Frame
public import Kraken.ToBytes
import Init.Data.List.Nat.Sum

@[expose] public section
namespace SnappyAsm.Spec

/-- Slice zero advances a single byte; each further slice appends one zero byte. -/
def crcTableEntry (slice index : Nat) : BitVec 32 :=
  crcBits (8 * (slice + 1)) (BitVec.ofNat 32 (index % 256))

/-- Exactly sixteen 256-entry slices, each entry little endian. -/
def crcTableBytes : List UInt8 :=
  (List.range 4096).flatMap fun index =>
    Int.toBytes 4 (crcTableEntry (index / 256) (index % 256)).toInt

theorem crcTableBytes_length : crcTableBytes.length = 16384 := by
  simp only [crcTableBytes, List.length_flatMap,
    Int.toBytes_length, List.length_range, List.map_const', List.sum_replicate_nat]

end SnappyAsm.Spec
