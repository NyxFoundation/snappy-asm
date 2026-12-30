module

public import SnappyAsm.X64.Frame.U24.Program
public import SnappyAsm.X64.Frame.Crc.Program

@[expose] public section
namespace SnappyAsm.X64.Exports
open Frame

abbrev Entry := String × String × Program

def entries : List Entry :=
  [("read-u24", U24.readSymbol, U24.readProgram),
   ("write-u24", U24.writeSymbol, U24.writeProgram),
   ("masked-crc32c", Crc.symbol, Crc.program)]

end SnappyAsm.X64.Exports
