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

/-- A table at the end of a released program: its symbol, its bytes, and whether other objects see
it. Each object has its own table. -/
structure Table where
  symbol : String
  bytes : List UInt8
  shared : Bool := false

/-- The programs that end in a table, by their symbols. -/
def tables : List (String × Table) :=
  [(Crc.symbol, ⟨Crc.tableSymbol, SnappyAsm.Spec.crcTableBytes, true⟩),
   (CrcFold.symbol false, ⟨Crc.tableSymbol, SnappyAsm.Spec.crcTableBytes, false⟩),
   (CrcFold.symbol true, ⟨Crc.tableSymbol, SnappyAsm.Spec.crcTableBytes, false⟩),
   (SnappyAsm.X64.Block.symbol,
     ⟨SnappyAsm.X64.Block.tagSymbol, SnappyAsm.Spec.Block.tagTableBytes, false⟩)]

def emitWithTable (name : String) (program : Kraken.X64.Program) (table : Table) : String :=
  String.intercalate "\n"
    ([".text", s!".globl {name}", s!".type {name}, @function"] ++
     (if table.shared then [s!".globl {table.symbol}", s!".hidden {table.symbol}"] else []) ++
     [s!".type {table.symbol}, @object", ".p2align 6", Kraken.X64.toATT program,
      s!".size {name}, {table.symbol}-{name}",
      s!".size {table.symbol}, {table.bytes.length}",
      ".section .note.GNU-stack,\"\",@progbits"]) ++ "\n"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] => IO.println (String.intercalate "\n" (SnappyAsm.X64.Exports.entries.map (·.1))); return 0
  | ["--tables"] =>
    IO.println (String.intercalate "\n" (tables.map fun (name, table) => s!"{name} {table.symbol}"))
    return 0
  | ["--table", name] =>
    match tables.lookup name with
    | some table => (← IO.getStdout).write ⟨table.bytes.toArray⟩; return 0
    | none => IO.eprintln s!"no table: {name}"; return 1
  | [name] =>
    match SnappyAsm.X64.Exports.entries.find? (fun e => e.1 == name) with
    | some (_, symbol, program) =>
      IO.print (match tables.lookup symbol with
        | some table => emitWithTable symbol program table
        | none => emitFunction symbol program)
      return 0
    | none => IO.eprintln s!"unknown entrypoint: {name}"; return 1
  | _ =>
    IO.eprintln "usage: lake exe emit {--list|--tables|--table SYMBOL|ENTRYPOINT}"
    return 1
