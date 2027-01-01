import SnappyAsm.X64.Frame.Crc.Loop
import SnappyAsm.X64.Frame.Crc.Rip
import SnappyAsm.X64.Frame.Return
import SnappyAsm.X64.Frame.Here

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec Std.ExtHashMap

set_option maxRecDepth 4096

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
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

theorem reload_exec (i : Nat) (code : Here P i publishCode) (s : MachineData) (C : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧ st.pc = (exe).addrOf (i + 1) ∧
        st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.r11.toBitVec = qwordAt C 11)
      ⟨s, (exe).addrOf i⟩ := by
  refine load_step 11 code.head hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mask_exec (i : Nat) (code : Here P i publishCode) (s : MachineData) (c : BitVec 32)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧
        st.pc = (exe).addrOf (i + 11) ∧ st.data.regs.rax = 0 ∧
        st.data.regs.r10.toBitVec = (maskCrc (c ^^^ 0xffffffff#32)).zeroExtend 64 ∧
        st.data.regs.r11 = s.regs.r11) ⟨s, (exe).addrOf (i + 1)⟩ := by
  refine const_step (code 1 (by decide)) rfl ?_
  refine xor_step (code 2 (by decide)) ?_
  intro f1
  refine move_step (code 3 (by decide)) rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine shr15_step (code 4 (by decide)) ?_
  intro f2
  refine shl17_step (code 5 (by decide)) ?_
  intro f3
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine or_step (code 6 (by decide)) ?_
  intro f4
  refine const_step (code 7 (by decide)) rfl ?_
  refine add_step (code 8 (by decide)) rfl ?_
  intro f5
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine and_step (code 9 (by decide)) ?_
  intro f6
  refine const_step (code 10 (by decide)) rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  change (((s.regs.r10.toBitVec ^^^ 0xffffffff#64) <<< 17 |||
    ((s.regs.r10.toBitVec ^^^ 0xffffffff#64) >>> 15)) + 0xa282ead8#64) &&& 0xffffffff#64 = _
  rw [hc]
  exact mask_arithmetic c

/-- The register in R10 is finished, masked and returned with the length of the context. -/
theorem publish_exec (i : Nat) (code : Here P i publishCode) (s : MachineData) (C : List UInt8)
    (c : BitVec 32) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hcrc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskCrc (c ^^^ 0xffffffff#32)).zeroExtend 64)
          (qwordAt C 11)).At p) ⋆ R) ra s st.data ∧ st.data.regs.rax = 0) ⟨s, (exe).addrOf i⟩ := by
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (reload_exec i code s C p _ hC hdi (swap hm)) ?_
  rintro ⟨v, pc⟩ ⟨hv, hvm, rfl, hvc, hvn⟩
  refine eventually_trans _ _ _ _ (mask_exec i code v c ((congrArg UInt64.toBitVec hvc).trans hcrc)) ?_
  rintro ⟨z, pc⟩ ⟨hz, hzm, rfl, ha, hmasked, hn⟩
  have hk := hz.trans hv
  refine eventually_weaken _ _ _ _ ?_ (return_exec (i + 11) (by
    intro j hj
    rw [Nat.add_assoc, code (11 + j) (by simp [publishCode]; omega)]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl) z C p ra R hC
    ((congrArg (fun x => x.regs.rdi.toBitVec) hk).trans hdi)
    (call_after hk hc (by rw [hzm, hvm]; exact hm)))
  rintro st ⟨hpc, hr, hax⟩
  refine ⟨hpc, ?_, hax.trans ha⟩
  have hlen : z.regs.r11.toBitVec = qwordAt C 11 := (congrArg UInt64.toBitVec hn).trans hvn
  rw [ha, hmasked, hlen] at hr
  exact ret_saved hk hr

end
end SnappyAsm.X64.Frame.Crc
