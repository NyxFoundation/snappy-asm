module

public import SnappyAsm.X64.Frame.U24.Program
public import SnappyAsm.X64.Frame.Crc.Program
public import SnappyAsm.X64.Frame.CrcFold.Program
public import SnappyAsm.X64.Block.Length.Program
public import SnappyAsm.X64.Block.Program
public import SnappyAsm.X64.Receive.Program

@[expose] public section
namespace SnappyAsm.X64.Exports

open Kraken.X64
open Frame

abbrev Entry := String × String × Program

def entries : List Entry :=
  [("read-u24", U24.readSymbol, U24.readProgram),
   ("write-u24", U24.writeSymbol, U24.writeProgram),
   ("masked-crc32c", Crc.symbol, Crc.program),
   ("masked-crc32c-clmul", CrcFold.symbol false, CrcFold.program false),
   ("copy-crc32c-clmul", CrcFold.symbol true, CrcFold.program true),
   ("block-length", Block.Length.symbol, Block.Length.program),
   ("decompress-block", Block.symbol, Block.program),
   ("receive-step", Receive.symbol, Receive.program)]

end SnappyAsm.X64.Exports
