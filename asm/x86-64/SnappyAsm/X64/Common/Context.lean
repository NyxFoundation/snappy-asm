module

public import SnappyAsm.X64.Common.Machine.Steps
public import Kraken.X64.SysV

@[expose] public section
namespace SnappyAsm.X64

open Kraken.X64

/-- Only the three result words of the family context are overwritten. -/
def writeResults (C : List UInt8) (status first second : BitVec 64) : List UInt8 :=
  setQword (setQword (setQword C 10 status) 11 first) 12 second

end SnappyAsm.X64
