import SnappyAsm.X64.Frame.Crc.LoopSteps

namespace SnappyAsm.X64.Frame.Crc
open Kraken (WellFormedLayout)
open SnappyAsm.Spec
open Std.ExtHashMap

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Induction on the owned input proves finite execution on every byte list,
including the empty list, without reading or changing any outside byte. -/
theorem loop_exec (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (s : MachineData) (c : BitVec 32) (hl : B.length < 2 ^ 64)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) (hsi : s.regs.rsi.toBitVec = p)
    (hn : s.regs.rdx.toBitVec = .ofNat 64 B.length)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) (hp : s.regs.r9.toBitVec = 0x82f63b78#64) :
    Eventually (step1 exe)
      (fun st => loopSaved st.data = loopSaved s ∧ st.pc = (exe).addrOf 62 ∧
        st.data.regs.r10.toBitVec = (crcBytes c B).zeroExtend 64) ⟨s, (exe).addrOf 6⟩ := by
  induction B generalizing p R s c with
  | nil =>
    refine eventually_weaken _ _ _ _ ?_ (gate_exec s _ hn)
    rintro st ⟨f, hs, hpc⟩
    exact ⟨by rw [hs]; rfl, hpc, by simpa only [hs, crcBytes] using hc⟩
  | cons b tail ih =>
    simp only [List.length_cons] at hl hn
    refine eventually_trans _ _ _ _ (gate_exec s _ hn) ?_
    rintro ⟨t, pc⟩ ⟨f, rfl, hpc⟩
    simp only [ite_eq_right (length_nonzero tail.length hl)] at hpc
    subst pc
    refine eventually_trans _ _ _ _ (byte_exec _ c b tail p R (by omega) hm hsi hc hp) ?_
    rintro ⟨u, pc⟩ ⟨hu, rfl, hvalue⟩
    refine eventually_trans _ _ _ _ (advance_exec u) ?_
    rintro ⟨v, pc⟩ ⟨hv, rfl, hptr, hcount, hcrc⟩
    have hk : loopSaved v = loopSaved s := hv.trans (loop_of_bit hu)
    have hmem : v.dmem = s.dmem := by
      have hh := congrArg MachineData.dmem hk
      exact hh
    have hin := swap (head_sep (hmem ▸ hm) (by omega))
    have hpoly : v.regs.r9.toBitVec = 0x82f63b78#64 :=
      (congrArg (fun x => x.regs.r9.toBitVec) hk).trans hp
    have ptr : v.regs.rsi.toBitVec = p + 1#64 := by
      have hi : u.regs.rsi.toBitVec = s.regs.rsi.toBitVec :=
        congrArg (fun x => x.regs.rsi.toBitVec) hu
      rw [hptr, hi, hsi]
    have count : v.regs.rdx.toBitVec = .ofNat 64 tail.length := by
      have hi : u.regs.rdx.toBitVec = s.regs.rdx.toBitVec :=
        congrArg (fun x => x.regs.rdx.toBitVec) hu
      rw [hcount, hi, hn]
      exact length_decrement tail.length
    refine eventually_weaken _ _ _ _ ?_ (ih (p + 1#64) _ v (crcByte c b) (by simp at hl; omega)
      hin ptr count ((congrArg UInt64.toBitVec hcrc).trans hvalue) hpoly)
    rintro st ⟨hkeep, hpc', hout⟩
    exact ⟨hkeep.trans hk, hpc', hout⟩

end
end SnappyAsm.X64.Frame.Crc
