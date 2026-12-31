import SnappyAsm.Spec.Frame
import SnappyAsm.Spec.Block.Decode

/-- The native tests feed decimal bytes to the executable pure Lean spec. -/
def parseBytes (line : String) : Except String (List UInt8) :=
  line.trimAscii.toString.splitOn " " |>.filter (· != "") |>.mapM fun token =>
    match token.toNat? with
    | some n => if n < 256 then .ok n.toUInt8 else .error "byte out of range"
    | none => .error "invalid decimal byte"

def blockLine (line : String) : Except String String := do
  let words := line.trimAscii.toString.splitOn " " |>.filter (· != "")
  let some capacity := words.head?.bind String.toNat? | .error "missing capacity"
  let bytes ← parseBytes (String.intercalate " " words.tail)
  let result := SnappyAsm.Spec.Block.decode bytes capacity
  let output := String.intercalate " " (result.output.map (toString ∘ UInt8.toNat))
  return s!"{result.status.code} {result.output.length} {result.consumed} {output}"

def lengthLine (line : String) : Except String String := do
  let bytes ← parseBytes line
  match SnappyAsm.Spec.Block.Length.decode bytes with
  | .error _ => return "1 0 0"
  | .ok header => return s!"0 {header.value} {header.consumed}"

def main (args : List String) : IO UInt32 := do
  if args != [] && args != ["--block"] && args != ["--length"] then
    IO.eprintln "usage: oracle [--block|--length]"
    return 1
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := if args == ["--block"] then blockLine line
      else if args == ["--length"] then lengthLine line else do
      let bytes ← parseBytes line
      pure s!"{(SnappyAsm.Spec.maskedCrc32c bytes).toNat}"
    match result with
    | .error msg => IO.eprintln msg; return 1
    | .ok result => output.putStrLn result
  return 0
