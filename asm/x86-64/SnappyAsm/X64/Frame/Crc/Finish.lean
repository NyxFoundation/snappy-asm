import SnappyAsm.X64.Frame.Crc.Loop
import SnappyAsm.X64.Frame.Crc.Rip
import SnappyAsm.X64.Frame.Return

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

theorem low32 (x : BitVec 64) :
    x &&& 0xffffffff#64 = (x.setWidth 32).setWidth 64 := by
  change x &&& (BitVec.allOnes 32).setWidth 64 = _
  rw [BitVec.and_setWidth_allOnes 32 32]
  symm
  exact BitVec.setWidth_eq_append (by decide)

theorem mask_extend (x : BitVec 32) :
    (((x.setWidth 64 <<< 17) ||| (x.setWidth 64 >>> 15)) + 0xa282ead8#64) &&&
      0xffffffff#64 = (maskCrc x).setWidth 64 := by
  rw [low32]
  apply congrArg (BitVec.setWidth 64)
  rw [← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]
  simp [maskCrc, BitVec.setWidth_add, BitVec.setWidth_shiftLeft_of_le,
    BitVec.setWidth_setWidth_of_le, BitVec.or_comm]
  congr 1
  rw [← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (BitVec.isLt (x >>> 15)),
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (x := x >>> 15) (by decide : 32 ≤ 64))]

theorem mask_arithmetic (c : BitVec 32) :
    let finalized := c.zeroExtend 64 ^^^ 0xffffffff#64
    (((finalized <<< 17) ||| (finalized >>> 15)) + 0xa282ead8#64) &&& 0xffffffff#64 =
      (maskCrc (c ^^^ 0xffffffff#32)).zeroExtend 64 := by
  have h : c.zeroExtend 64 ^^^ 0xffffffff#64 = (c ^^^ 0xffffffff#32).setWidth 64 := by
    simp
  dsimp only
  rw [h]
  exact mask_extend _

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem mask_exec (s : MachineData) (c : BitVec 32)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧
        st.pc = (exe).addrOf 83 ∧ st.data.regs.rax = 0 ∧
        st.data.regs.r10.toBitVec = (maskCrc (c ^^^ 0xffffffff#32)).zeroExtend 64 ∧
        st.data.regs.r11 = s.regs.r11) ⟨s, (exe).addrOf 73⟩ := by
  refine const_step rfl rfl ?_
  refine xor_step rfl ?_
  intro f1
  refine move_step rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine shr15_step rfl ?_
  intro f2
  refine shl17_step rfl ?_
  intro f3
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_step rfl ?_
  intro f4
  refine const_step rfl rfl ?_
  refine add_step rfl rfl ?_
  intro f5
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine and_step rfl ?_
  intro f6
  refine const_step rfl rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  change (((s.regs.r10.toBitVec ^^^ 0xffffffff#64) <<< 17 |||
    ((s.regs.r10.toBitVec ^^^ 0xffffffff#64) >>> 15)) + 0xa282ead8#64) &&& 0xffffffff#64 = _
  rw [hc]
  exact mask_arithmetic c

end
end SnappyAsm.X64.Frame.Crc
