module

import SnappyAsm.X64.Frame.U24.Program
import SnappyAsm.X64.Frame.Crc.Program
import Kraken.X64.PrintATT

open SnappyAsm.X64.Frame

/-- Only ELF metadata surrounds the exact Program used by the machine theorem. -/
def emitFunction (name : String) (program : Program) : String :=
  String.intercalate "\n"
    [".text", s!".globl {name}", s!".type {name}, @function",
     Kraken.X64.toATT program, s!".size {name}, .-{name}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["read-u24"] => IO.print (emitFunction U24.readSymbol U24.readProgram); return 0
  | ["write-u24"] => IO.print (emitFunction U24.writeSymbol U24.writeProgram); return 0
  | ["masked-crc32c"] => IO.print (emitFunction Crc.symbol Crc.program); return 0
  | _ =>
    IO.eprintln "usage: lake exe emit {read-u24|write-u24|masked-crc32c}"
    return 1
