import SnappyAsm.X64.Frame.U24.Program
import SnappyAsm.Spec.Frame
import SnappyAsm.X64.Frame.Shifts
import SnappyAsm.X64.Frame.Return

open SnappyAsm.Spec

namespace SnappyAsm.X64.Frame.U24

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

set_option maxHeartbeats 2000000

theorem read_arithmetic (a b c : UInt8) :
    (a.toBitVec.zeroExtend 64 ||| (b.toBitVec.zeroExtend 64 <<< 8)) |||
      (c.toBitVec.zeroExtend 64 <<< 16) = readU24 a b c := by
  unfold readU24
  simp only [BitVec.zeroExtend_eq_setWidth]
  rw [BitVec.setWidth_append_append_eq_shiftLeft_setWidth_or]
  have commute (x y z : BitVec 64) : (x ||| y) ||| z = (z ||| y) ||| x := by
    rw [BitVec.or_comm (x ||| y) z, BitVec.or_comm x y, BitVec.or_assoc]
  exact commute _ _ _

section
variable [WellFormedLayout readProgram]
local notation "exe" => Kraken.Program.toExecutable readProgram

theorem read_body (s : MachineData) (C : List UInt8) (a b c : UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq ([a, b, c].At (qwordAt C 10)) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧
        st.pc = (exe).addrOf 11 ∧ st.data.regs.rax = 0 ∧
        st.data.regs.r10.toBitVec = readU24 a b c ∧ st.data.regs.r11 = 3)
      ⟨s, (exe).addrOf 0⟩ := by
  have hb := swap hm
  refine label_step rfl ?_
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine load_byte_step 0 rfl hb (by simp) (by simp) rfl ?_
  refine load_byte_step 1 rfl hb (by simp) (by simp) rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine shl8_step rfl ?_
  intro f1
  refine or_step rfl ?_
  intro f2
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine load_byte_step 2 rfl hb (by simp) (by simp) rfl ?_
  refine shl16_step rfl ?_
  intro f3
  refine or_step rfl ?_
  intro f4
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  change (BitVec.ofNat 64 a.toNat ||| (BitVec.ofNat 64 b.toNat <<< 8)) |||
    (BitVec.ofNat 64 c.toNat <<< 16) = readU24 a b c
  rw [byte_zeroExtend, byte_zeroExtend, byte_zeroExtend]
  exact read_arithmetic a b c

/-- Every three-byte input is read exactly, with unchanged input/frame, only
three context result words changed, and all System V obligations preserved. -/
theorem readU24_spec (C : List UInt8) (a b c : UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 10)) ⋆ R)) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((writeResults C 0#64 (readU24 a b c) 3#64).At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 10)) ⋆ R)) ra s t ∧ t.regs.rax = 0) := by
  rintro s ⟨hc, hdi⟩
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  have hm' := swap hm
  rw [sep_comm_l (RetCell ra s.regs.rsp.toBitVec)] at hm'
  refine eventually_trans _ _ _ _ (read_body s C a b c p _ hC hdi hm') ?_
  rintro ⟨t, pc⟩ ⟨hk, hmem, rfl, ha, hv, hn⟩
  have hcall := call_after hk hc (hmem ▸ hm)
  have hdi' : t.regs.rdi.toBitVec = p :=
    (congrArg (fun v => v.regs.rdi.toBitVec) hk).trans hdi
  refine eventually_weaken _ _ _ _ ?_
    (return_exec 11 (by
      intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl) t C p ra _ hC hdi' hcall)
  rintro st ⟨hpc, hr, hax⟩
  dsimp only at ha hv hn
  refine ⟨hpc, ?_, hax.trans ha⟩
  simpa only [ha, hv, hn, show (0 : UInt64).toBitVec = 0#64 from rfl,
    show (3 : UInt64).toBitVec = 3#64 from rfl] using ret_saved hk hr

end
end SnappyAsm.X64.Frame.U24
