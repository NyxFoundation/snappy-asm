import SnappyAsm.X64.Frame.Crc.LoopSteps

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem tail_loop_exec (B : List UInt8) (p table : BitVec 64) (R : Mem 64 → Prop)
    (s : MachineData) (c : BitVec 32) (hl : B.length < 2 ^ 64)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (crcTableBytes.At table) ⋆ R))
    (hsi : s.regs.rsi.toBitVec = p) (hn : s.regs.r11.toBitVec = .ofNat 64 B.length)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) (hp : s.regs.r8.toBitVec = table) :
    Eventually (step1 exe)
      (fun st => loopSaved st.data = loopSaved s ∧ st.pc = (exe).addrOf 71 ∧
        st.data.regs.r10.toBitVec = (crcBytes c B).zeroExtend 64) ⟨s, (exe).addrOf 60⟩ := by
  induction B generalizing p R s c with
  | nil =>
    refine eventually_weaken _ _ _ _ ?_ (tail_gate_exec s _ hn)
    rintro st ⟨f, hs, hpc⟩
    exact ⟨by rw [hs]; rfl, hpc, by simpa only [hs, crcBytes] using hc⟩
  | cons b B ih =>
    simp only [List.length_cons] at hl hn
    refine eventually_trans _ _ _ _ (tail_gate_exec s _ hn) ?_
    rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
    simp only [ite_eq_right (count_nonzero B.length hl)] at hpc
    subst pc
    refine eventually_trans _ _ _ _ (tail_byte_exec _ c b B p table R (by omega) hm hsi hp hc) ?_
    rintro ⟨u, pc⟩ ⟨hu, rfl, hvalue⟩
    refine eventually_trans _ _ _ _ (tail_advance_exec u) ?_
    rintro ⟨v, pc⟩ ⟨hv, rfl, hptr, hcount, hcrc⟩
    have hk : loopSaved v = loopSaved s := hv.trans (loop_of_work hu)
    have hmem : v.dmem = s.dmem := by
      have hh := congrArg MachineData.dmem hk
      exact hh
    have hin := head_sep (hmem ▸ hm) (by omega)
    rw [sep_comm_l (Eq ([b].At p)), sep_comm_l (Eq ([b].At p))] at hin
    have htable : v.regs.r8.toBitVec = table :=
      (congrArg (fun x => x.regs.r8.toBitVec) hk).trans hp
    have ptr : v.regs.rsi.toBitVec = p + 1#64 := by
      have hi : u.regs.rsi.toBitVec = s.regs.rsi.toBitVec :=
        congrArg (fun x => x.regs.rsi.toBitVec) hu
      rw [hptr, hi, hsi]
    have count : v.regs.r11.toBitVec = .ofNat 64 B.length := by
      have hi : u.regs.r11.toBitVec = s.regs.r11.toBitVec :=
        congrArg (fun x => x.regs.r11.toBitVec) hu
      rw [hcount, hi, hn]
      simpa using count_sub (B.length + 1) 1 (by omega)
    refine eventually_weaken _ _ _ _ ?_ (ih (p + 1#64) _ v (crcByte c b) (by simp at hl; omega)
      hin ptr count ((congrArg UInt64.toBitVec hcrc).trans hvalue) htable)
    rintro st ⟨hkeep, hpc', hout⟩
    exact ⟨hkeep.trans hk, hpc', hout⟩

end
end SnappyAsm.X64.Frame.Crc
