import SnappyAsm.Spec.Frame

/-- The native tests feed decimal bytes to the executable pure Lean spec. -/
def parseBytes (line : String) : Except String (List UInt8) :=
  line.trimAscii.toString.splitOn " " |>.filter (· != "") |>.mapM fun token =>
    match token.toNat? with
    | some n => if n < 256 then .ok n.toUInt8 else .error "byte out of range"
    | none => .error "invalid decimal byte"

def main : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match parseBytes line with
    | .error msg => IO.eprintln msg; return 1
    | .ok bytes =>
      output.putStrLn s!"{(SnappyAsm.Spec.maskedCrc32c bytes).toNat}"
  return 0
