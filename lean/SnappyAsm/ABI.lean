module

public import Kraken.X64.SysV

@[expose] public section
namespace SnappyAsm

/-- The family context ABI passes 32 little-endian u64 words in RDI. -/
def contextWords : Nat := 32
def contextBytes : Nat := 8 * contextWords

theorem contextBytes_eq : contextBytes = 256 := rfl

end SnappyAsm
