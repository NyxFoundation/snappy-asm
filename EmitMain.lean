module

import SnappyAsm.X64.Exports
import Kraken.X64.PrintATT

open SnappyAsm.X64.Frame

/-- Only ELF metadata surrounds the exact Program used by the machine theorem. -/
def emitFunction (name : String) (program : Kraken.X64.Program) : String :=
  String.intercalate "\n"
    [".text", s!".globl {name}", s!".type {name}, @function",
     ".p2align 6", Kraken.X64.toATT program, s!".size {name}, .-{name}",
     ".section .note.GNU-stack,\"\",@progbits"] ++ "\n"

/-- A program followed by the CRC table. Each object has its own table; only that of the table
program is visible to other objects. -/
def emitWithTable (name : String) (program : Kraken.X64.Program) (shared : Bool) : String :=
  String.intercalate "\n"
    ([".text", s!".globl {name}", s!".type {name}, @function"] ++
     (if shared then [s!".globl {Crc.tableSymbol}", s!".hidden {Crc.tableSymbol}"] else []) ++
     [s!".type {Crc.tableSymbol}, @object", ".p2align 6", Kraken.X64.toATT program,
      s!".size {name}, {Crc.tableSymbol}-{name}",
      s!".size {Crc.tableSymbol}, {SnappyAsm.Spec.crcTableBytes.length}",
      ".section .note.GNU-stack,\"\",@progbits"]) ++ "\n"

def tableSymbols : List String := [Crc.symbol, CrcFold.symbol false, CrcFold.symbol true]

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] => IO.println (String.intercalate "\n" (SnappyAsm.X64.Exports.entries.map (·.1))); return 0
  | ["--crc-table"] =>
    (← IO.getStdout).write ⟨SnappyAsm.Spec.crcTableBytes.toArray⟩
    return 0
  | ["--crc-table-symbols"] =>
    IO.println (String.intercalate "\n" (Crc.tableSymbol :: tableSymbols))
    return 0
  | [name] =>
    match SnappyAsm.X64.Exports.entries.find? (fun e => e.1 == name) with
    | some (_, symbol, program) =>
      IO.print (if tableSymbols.contains symbol
        then emitWithTable symbol program (symbol == Crc.symbol)
        else emitFunction symbol program)
      return 0
    | none => IO.eprintln s!"unknown entrypoint: {name}"; return 1
  | _ =>
    IO.eprintln "usage: lake exe emit {--list|--crc-table|--crc-table-symbols|ENTRYPOINT}"
    return 1
