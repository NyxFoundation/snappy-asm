import Std

namespace SnappyAsm.Spec.Block.Length

inductive Error where
  | truncated | overflow
  deriving DecidableEq, BEq, Repr

structure Decoded where
  value : Nat
  consumed : Nat
  deriving DecidableEq, BEq, Repr

/-- Unsigned 32-bit length preamble; nonminimal encodings of at most five bytes
are accepted. A fifth byte above 15 also rejects a continuation bit. -/
def decodeLoop : Nat → Nat → Nat → List UInt8 → Except Error Decoded
  | 0, _, _, _ => .error .overflow
  | _ + 1, _, _, [] => .error .truncated
  | fuel + 1, index, value, byte :: rest =>
    if index == 4 && byte.toNat > 15 then .error .overflow
    else
      let result := value + (byte.toNat % 128) * 2 ^ (7 * index)
      if byte.toNat < 128 then .ok ⟨result, index + 1⟩
      else decodeLoop fuel (index + 1) result rest

def decode (bytes : List UInt8) : Except Error Decoded := decodeLoop 5 0 0 bytes

example : decode [] = .error .truncated := by rfl
example : decode [0] = .ok ⟨0, 1⟩ := by rfl
example : decode [128, 128, 128, 128, 0] = .ok ⟨0, 5⟩ := by rfl
example : decode [255, 255, 255, 255, 15] = .ok ⟨4294967295, 5⟩ := by rfl
example : decode [128, 128, 128, 128, 16] = .error .overflow := by rfl
example : decode [128, 128, 128, 128, 128, 0] = .error .overflow := by rfl

end SnappyAsm.Spec.Block.Length
