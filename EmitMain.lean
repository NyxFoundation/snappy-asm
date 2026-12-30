module

import SnappyAsm.X64.Frame.U24.Program
import SnappyAsm.X64.Frame.Crc.Program
import Kraken.X64.PrintATT

open SnappyAsm.X64.Frame

def entrypoints : List (String × String × Program) :=
  [("read-u24", U24.readSymbol, U24.readProgram),
   ("write-u24", U24.writeSymbol, U24.writeProgram),
   ("masked-crc32c", Crc.symbol, Crc.program)]

/-- Only ELF metadata surrounds the exact Program used by the machine theorem. -/
def emitFunction (name : String) (program : Program) : String :=
  String.intercalate "\n"
    [".text", s!".globl {name}", s!".type {name}, @function",
     Kraken.X64.toATT program, s!".size {name}, .-{name}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

def emitCrc : String :=
  String.intercalate "\n"
    [".text", s!".globl {Crc.symbol}", s!".type {Crc.symbol}, @function",
     s!".globl {Crc.tableSymbol}", s!".hidden {Crc.tableSymbol}",
     s!".type {Crc.tableSymbol}, @object", Kraken.X64.toATT Crc.program,
     s!".size {Crc.symbol}, {Crc.tableSymbol}-{Crc.symbol}",
     s!".size {Crc.tableSymbol}, {SnappyAsm.Spec.crcTableBytes.length}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] => IO.println (String.intercalate "\n" (entrypoints.map (·.1))); return 0
  | ["--crc-table"] =>
    (← IO.getStdout).write ⟨SnappyAsm.Spec.crcTableBytes.toArray⟩
    return 0
  | ["--crc-table-symbols"] =>
    IO.println s!"{Crc.symbol}\n{Crc.tableSymbol}"
    return 0
  | [name] =>
    match entrypoints.find? (fun e => e.1 == name) with
    | some (_, symbol, program) =>
      IO.print (if symbol == Crc.symbol then emitCrc else emitFunction symbol program)
      return 0
    | none => IO.eprintln s!"unknown entrypoint: {name}"; return 1
  | _ =>
    IO.eprintln "usage: lake exe emit {--list|--crc-table|--crc-table-symbols|ENTRYPOINT}"
    return 1
