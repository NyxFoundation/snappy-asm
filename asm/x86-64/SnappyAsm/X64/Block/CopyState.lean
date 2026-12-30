import SnappyAsm.X64.Block.MemorySteps

namespace SnappyAsm.X64.Block
open Std.ExtHashMap

/-- Copy loops may change cursors, scratch registers, arithmetic flags and
owned output. The declared remainder and all other registers stay fixed. -/
def copySaved (s : MachineData) : MachineData :=
  {s with
    regs := {s.regs with rax := 0, rcx := 0, rsi := 0, r8 := 0, r11 := 0}
    status := .mk false false false false false false
    dmem := ∅}

theorem loaded_low_byte (g : Reg64s) (byte : UInt8) :
    (g.set64 .rax (.ofNat 64 byte.toNat)).get .al = byte.toBitVec := by
  simp only [Reg64s.set64, Reg64s.get, Reg64s.get64, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop]
  change ((BitVec.ofNat 64 byte.toNat).extractLsb' 0 64).extractLsb' 0 8 = _
  rw [BitVec.extractLsb'_eq_self]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt byte.toNat_lt,
    Nat.mod_eq_of_lt (show byte.toNat < 2 ^ 64 by have := byte.toNat_lt; omega)]

end SnappyAsm.X64.Block
