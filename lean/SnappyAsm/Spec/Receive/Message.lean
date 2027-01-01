import SnappyAsm.Spec.Frame
import SnappyAsm.Spec.Block.Decode

/-! # One message on the wire

A length of at most 64 bits, and after it Snappy frames until their data has that length. This
file says which bytes are such a message. It has no order of reading, no state and no buffer. -/

namespace SnappyAsm.Spec.Receive

/-- Seven bits of every byte, the lowest first. -/
def base128 : List UInt8 → Nat
  | [] => 0
  | byte :: rest => byte.toNat % 128 + 128 * base128 rest

/-- `bytes` is the number `n`: every byte but the last has its top bit set. Leading zeros are
allowed, as in Verity's reader. -/
structure Length (bytes : List UInt8) (n : Nat) : Prop where
  size : bytes.length ≤ 10
  more : ∀ byte ∈ bytes.dropLast, 128 ≤ byte.toNat
  last : ∃ byte, bytes.getLast? = some byte ∧ byte.toNat < 128
  value : base128 bytes = n
  word : n < 2 ^ 64

structure Frame where
  kind : UInt8
  body : List UInt8

def Frame.bytes (f : Frame) : List UInt8 :=
  f.kind :: byteAt (.ofNat 64 f.body.length) 0 :: byteAt (.ofNat 64 f.body.length) 8 ::
    byteAt (.ofNat 64 f.body.length) 16 :: f.body

/-- `sNaPpY`. -/
def magic : List UInt8 := [0x73, 0x4e, 0x61, 0x50, 0x70, 0x59]

def maxBody : Nat := 76490
def maxBlock : Nat := 65536

/-- The bytes `data` after the checksum that a data frame starts with. -/
def checked (body data : List UInt8) : Prop :=
  4 ≤ body.length ∧ data.length ≤ maxBlock ∧
    Block.littleEndian (body.take 4) = (maskedCrc32c data).toNat

/-- The frame is well formed and adds `data` to the message. -/
def Frame.Holds (f : Frame) (data : List UInt8) : Prop :=
  f.body.length ≤ maxBody ∧
  if f.kind = 255 then f.body = magic ∧ data = []
  else if f.kind = 0 then
    checked f.body data ∧ ∃ consumed, Block.decode (f.body.drop 4) data.length = ⟨.ok, data, consumed⟩
  else if f.kind = 1 then checked f.body data ∧ data = f.body.drop 4
  else 128 ≤ f.kind.toNat ∧ data = []

/-- The frames of a message may take this many bytes in all. -/
def limit (n : Nat) : Nat := n + n / 6 + 1024

/-- `wire` is a message of at most `cap` bytes, and `data` is what it says. -/
def Message (cap : Nat) (data wire : List UInt8) : Prop :=
  ∃ (size : List UInt8) (frames : List (Frame × List UInt8)),
    wire = size ++ (frames.map (·.1.bytes)).flatten ∧
    Length size data.length ∧ data.length ≤ cap ∧
    (∃ rest, frames = (⟨255, magic⟩, []) :: rest) ∧
    (∀ f ∈ frames, f.1.Holds f.2) ∧
    data = (frames.map (·.2)).flatten ∧
    (frames.map (·.1.bytes)).flatten.length ≤ limit data.length ∧
    -- No frame follows the one that completes the message.
    ∀ k, 0 < k → k < frames.length → ((frames.take k).map (·.2)).flatten.length < data.length

end SnappyAsm.Spec.Receive
