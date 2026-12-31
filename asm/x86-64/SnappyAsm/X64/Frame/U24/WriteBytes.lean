import SnappyAsm.X64.Frame.U24.Program
import SnappyAsm.Spec.Frame
import SnappyAsm.X64.Frame.Shifts

open SnappyAsm.Spec

namespace SnappyAsm.X64.Frame.U24

open Kraken.X64
open Kraken (WellFormedLayout)
open Std.ExtHashMap

set_option maxHeartbeats 1000000

section
variable [WellFormedLayout writeProgram]
local notation "exe" => Kraken.Program.toExecutable writeProgram

theorem write_bytes (s : MachineData) (v : BitVec 64) (a b c : UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ([a, b, c].At p) ⋆ R)
    (hdx : s.regs.rdx.toBitVec = p) (hax : s.regs.rax.toBitVec = v) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.pc = (exe).addrOf 12 ∧
        (st.data.dmem =⋆ Eq ([byteAt v 0, byteAt v 8, byteAt v 16].At p) ⋆ R) ∧
        st.data.regs.r11 = s.regs.r11)
      ⟨s, (exe).addrOf 7⟩ := by
  refine store_head_step (byteAt v 0) rfl hm (by simp) ?_ ?_ ?_
  · simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using hdx
  · simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop,
      byteAt, hax]
  intro m1 hm1
  refine shr8_step rfl ?_
  intro f1
  refine store_head_step (byteAt v 8) rfl (swap (head_sep hm1 (by simp))) (by simp) ?_ ?_ ?_
  · change s.regs.rdx.toBitVec + 1#64 = p + 1#64; rw [hdx]
  · simp [Reg64s.get, Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset,
      BitVec.take, BitVec.drop, byteAt, hax]
  intro m2 hm2
  refine shr8_step rfl ?_
  intro f2
  refine store_head_step (byteAt v 16) rfl (swap (head_sep hm2 (by simp))) (by simp) ?_ ?_ ?_
  · change s.regs.rdx.toBitVec + 2#64 = p + 1#64 + 1#64
    rw [hdx, BitVec.add_assoc]; rfl
  · simp only [Reg64s.get, Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset,
      BitVec.take, BitVec.drop, byteAt, hax]
    change ((v >>> 8 >>> 8).extractLsb' 0 64).extractLsb' 0 8 = (v >>> 16).extractLsb' 0 8
    rw [← BitVec.shiftRight_add, BitVec.extractLsb'_eq_self]
  intro m3 hm3
  have hj := join_head (swap hm3) (by simp)
  have hk := join_head (swap hj) (by simp)
  exact Eventually.done _ ⟨rfl, rfl, hk, rfl⟩

end
end SnappyAsm.X64.Frame.U24
