import SnappyAsm.X64.Frame.Crc.TableState

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

theorem mask_byte (w : BitVec 64) : w &&& 255#64 = (w.setWidth 8).zeroExtend 64 := by
  have h := BitVec.and_setWidth_allOnes 56 8 w
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq_append (by decide : 8 ≤ 64)]
  exact h

theorem tail_arithmetic (c : BitVec 32) (b : UInt8) :
    ((c.zeroExtend 64 >>> 8).setWidth 32 ^^^
      crcTableEntry 0 (lowByte (b.toBitVec.zeroExtend 64 ^^^ c.zeroExtend 64)).toNat) =
      crcByte c b := by
  have low : ((b.toBitVec.zeroExtend 64 ^^^ c.zeroExtend 64).setWidth 8).zeroExtend 32 =
      ((c ^^^ b.toBitVec.zeroExtend 32).setWidth 8).zeroExtend 32 := by
    simp [BitVec.xor_comm]
  have shift : (c.zeroExtend 64 >>> 8).setWidth 32 =
      (c ^^^ b.toBitVec.zeroExtend 32) >>> 8 := by
    have small : (c.zeroExtend 64 >>> 8).setWidth 32 = c >>> 8 := by
      rw [BitVec.zeroExtend_eq_setWidth, ← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [small, BitVec.ushiftRight_xor_distrib, BitVec.zeroExtend_eq_setWidth,
      ← BitVec.setWidth_ushiftRight (by decide : 8 ≤ 32)]
    simp only [BitVec.ushiftRight_eq_zero (by decide : 8 ≤ 8), BitVec.setWidth_zero, BitVec.xor_zero]
  rw [crcTableEntry_low, low, shift, BitVec.xor_comm]
  exact (crcBits_byte (c ^^^ b.toBitVec.zeroExtend 32)).symm

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem tail_byte_exec (s : MachineData) (c : BitVec 32) (b : UInt8) (B : List UInt8)
    (p table : BitVec 64) (R : Mem 64 → Prop) (hl : B.length + 1 ≤ 2 ^ 64)
    (hm : s.dmem =⋆ Eq ((b :: B).At p) ⋆ (Eq (crcTableBytes.At table) ⋆ R))
    (hsi : s.regs.rsi.toBitVec = p) (hp : s.regs.r8.toBitVec = table)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => workSaved st.data = workSaved s ∧ st.pc = (exe).addrOf 68 ∧
        st.data.regs.r10.toBitVec = (crcByte c b).zeroExtend 64)
      ⟨s, (exe).addrOf 63⟩ := by
  refine load_byte_step 0 rfl hm (by simp) hl ?_ ?_
  · change s.regs.rsi.toBitVec + 0#64 = p + 0#64; rw [hsi]
  refine xor_step rfl ?_
  intro f1
  refine and_const_step rfl ?_
  intro f2
  refine shr8_step rfl ?_
  intro f3
  have htab := hm
  rw [sep_comm_l] at htab
  refine xor_table_step 0
    (lowByte (BitVec.ofNat 64 b.toNat ^^^ s.regs.r10.toBitVec)).toNat (by decide)
    (UInt8.toNat_lt _) rfl htab ?_ ?_
  · change s.regs.r8.toBitVec + ((BitVec.ofNat 64 b.toNat ^^^ s.regs.r10.toBitVec)
      &&& 255#64) * 4#64 + 0#64 = _
    rw [hp, mask_byte]
    exact byte_index_address _ 0 _
  intro f4
  refine Eventually.done _ ⟨rfl, rfl, ?_⟩
  change ((s.regs.r10.toBitVec >>> 8).setWidth 32 ^^^
    crcTableEntry 0 (lowByte (BitVec.ofNat 64 b.toNat ^^^ s.regs.r10.toBitVec)).toNat).zeroExtend 64 = _
  rw [hc, byte_zeroExtend, tail_arithmetic]

end
end SnappyAsm.X64.Frame.Crc
