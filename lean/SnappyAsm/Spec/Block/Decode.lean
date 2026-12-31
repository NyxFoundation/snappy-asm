import SnappyAsm.Spec.Block.Tag

namespace SnappyAsm.Spec.Block

inductive Status where
  | ok | malformed | capacity
  deriving DecidableEq, BEq, Repr

def Status.code : Status → Nat
  | .ok => 0
  | .malformed => 1
  | .capacity => 2

structure Result where
  status : Status
  output : List UInt8
  consumed : Nat
  deriving DecidableEq, BEq, Repr

/-- Sequential overlapping backreference expansion, from the evolving output.
The validity argument ensures no read of bytes predating the produced prefix. -/
def copyBack : (count : Nat) → (output : List UInt8) → (offset : Nat) →
    (0 < offset ∧ offset ≤ output.length) → List UInt8
  | 0, output, _, _ => output
  | count + 1, output, offset, valid =>
    let byte := output[output.length - offset]'(by omega)
    copyBack count (output ++ [byte]) offset (by simp; omega)

/-- Each completed tag consumes at least one byte. Fuel equal to the initial
input length bounds all executions, even malformed ones. EOF is checked first. -/
def decodeBody (fuel : Nat) (input : List UInt8) (declared : Nat)
    (output : List UInt8) : Status × List UInt8 :=
  if input.isEmpty then
    (if output.length = declared then .ok else .malformed, output)
  else match fuel with
  | 0 => (.malformed, output)
  | fuel + 1 =>
    match readTag input with
    | none => (.malformed, output)
    | some tag =>
      if output.length + tag.length > declared then (.malformed, output)
      else if tag.literal then
        let rest := input.drop tag.consumed
        if tag.length > rest.length then (.malformed, output)
        else decodeBody fuel (rest.drop tag.length) declared (output ++ rest.take tag.length)
      else if valid : 0 < tag.offset ∧ tag.offset ≤ output.length then
        decodeBody fuel (input.drop tag.consumed) declared
          (copyBack tag.length output tag.offset valid)
      else (.malformed, output)

/-- Full raw block decode. Invalid header precedes capacity failure, which
precedes body validation. Rejection exposes only a completed-tag prefix. -/
def decode (input : List UInt8) (capacity : Nat) : Result :=
  match Length.decode input with
  | .error _ => ⟨.malformed, [], 0⟩
  | .ok header =>
    if header.value > capacity then ⟨.capacity, [], 0⟩
    else
      let (status, output) := decodeBody input.length (input.drop header.consumed) header.value []
      ⟨status, output, if status = .ok then input.length else 0⟩

/-- The initial contract never changes bytes after the completed-tag prefix,
on success or rejection. Callers must discard every error output. -/
def outputBuffer (result : Result) (initial : List UInt8) : List UInt8 :=
  result.output ++ initial.drop result.output.length

example : decode [] 80 = ⟨.malformed, [], 0⟩ := by rfl
example : decode [0] 80 = ⟨.ok, [], 1⟩ := by rfl
example : decode [1, 0, 65] 80 = ⟨.ok, [65], 3⟩ := by rfl
example : decode [2, 4, 65] 80 = ⟨.malformed, [], 0⟩ := by rfl
example : decode [2, 0, 65] 80 = ⟨.malformed, [65], 0⟩ := by rfl
example : decode [2, 4, 65, 66] 1 = ⟨.capacity, [], 0⟩ := by rfl
example : decode [5, 0, 65, 1, 1] 80 = ⟨.ok, [65, 65, 65, 65, 65], 5⟩ := by rfl
example : decode [5, 0, 65, 1, 0] 80 = ⟨.malformed, [65], 0⟩ := by rfl
example : decode [1, 0, 65, 0] 80 = ⟨.malformed, [65], 0⟩ := by rfl

end SnappyAsm.Spec.Block
