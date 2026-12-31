module

public import SnappyAsm.X64.Frame.U24.Program
public import SnappyAsm.X64.Frame.Crc.Program
public import SnappyAsm.X64.Block.Length.Program
public import SnappyAsm.X64.Block.Program

@[expose] public section
namespace SnappyAsm.X64.Exports

open Kraken.X64
open Frame

abbrev Entry := String × String × Program

def entries : List Entry :=
  [("read-u24", U24.readSymbol, U24.readProgram),
   ("write-u24", U24.writeSymbol, U24.writeProgram),
   ("masked-crc32c", Crc.symbol, Crc.program),
   ("block-length", Block.Length.symbol, Block.Length.program),
   ("decompress-block", Block.symbol, Block.program)]

end SnappyAsm.X64.Exports
