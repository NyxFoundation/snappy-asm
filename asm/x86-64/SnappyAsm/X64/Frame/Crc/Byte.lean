import SnappyAsm.X64.Frame.Crc.Bit

namespace SnappyAsm.X64.Frame.Crc
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

theorem bit_locations (k : Fin 8) (j : Fin 6) :
    program[11 + 6 * k.val + j.val]? = bitCode[j.val]? := by
  revert k j
  decide

theorem mix_arithmetic (c : BitVec 32) (b : UInt8) :
    c.zeroExtend 64 ^^^ b.toBitVec.zeroExtend 64 =
      (c ^^^ b.toBitVec.zeroExtend 32).zeroExtend 64 := by
  simp

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem bits_exec (fuel : Nat) (hf : fuel ≤ 8) (s : MachineData) (c : BitVec 32)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) (hp : s.regs.r9.toBitVec = 0x82f63b78#64) :
    Eventually (step1 exe)
      (fun st => bitSaved st.data = bitSaved s ∧ st.pc = (exe).addrOf 59 ∧
        st.data.regs.r10.toBitVec = (crcBits fuel c).zeroExtend 64)
      ⟨s, (exe).addrOf (11 + 6 * (8 - fuel))⟩ := by
  induction fuel generalizing s c with
  | zero => exact Eventually.done _ ⟨rfl, rfl, hc⟩
  | succ fuel ih =>
    refine eventually_trans _ _ _ _ (bit_exec (11 + 6 * (8 - (fuel + 1)))
      (fun j hj => bit_locations ⟨8 - (fuel + 1), by omega⟩ ⟨j, hj⟩) s c hc hp) ?_
    rintro ⟨t, pc⟩ ⟨hk, hpc, hcrc⟩
    have next : 11 + 6 * (8 - (fuel + 1)) + 6 = 11 + 6 * (8 - fuel) := by omega
    rw [next] at hpc
    dsimp only at hpc
    subst pc
    have poly : t.regs.r9.toBitVec = 0x82f63b78#64 :=
      (congrArg (fun v => v.regs.r9.toBitVec) hk).trans hp
    refine eventually_weaken _ _ _ _ ?_ (ih (by omega) t (crcBit c) hcrc poly)
    rintro st ⟨hkeep, hpc', hvalue⟩
    exact ⟨hkeep.trans hk, hpc', hvalue⟩

theorem mix_exec (s : MachineData) (c : BitVec 32) (b : UInt8) (tail : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (hl : tail.length + 1 ≤ 2 ^ 64)
    (hm : s.dmem =⋆ Eq ((b :: tail).At p) ⋆ R)
    (hsi : s.regs.rsi.toBitVec = p) (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => bitSaved st.data = bitSaved s ∧ st.pc = (exe).addrOf 11 ∧
        st.data.regs.r10.toBitVec = (c ^^^ b.toBitVec.zeroExtend 32).zeroExtend 64)
      ⟨s, (exe).addrOf 9⟩ := by
  refine load_byte_step 0 rfl hm (by simp) hl ?_ ?_
  · change s.regs.rsi.toBitVec + 0#64 = p + 0#64
    rw [hsi]
  refine xor_step rfl ?_
  intro f
  refine Eventually.done _ ⟨rfl, rfl, ?_⟩
  change s.regs.r10.toBitVec ^^^ BitVec.ofNat 64 b.toNat = _
  rw [hc, byte_zeroExtend]
  exact mix_arithmetic c b

theorem byte_exec (s : MachineData) (c : BitVec 32) (b : UInt8) (tail : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (hl : tail.length + 1 ≤ 2 ^ 64)
    (hm : s.dmem =⋆ Eq ((b :: tail).At p) ⋆ R)
    (hsi : s.regs.rsi.toBitVec = p) (hc : s.regs.r10.toBitVec = c.zeroExtend 64)
    (hp : s.regs.r9.toBitVec = 0x82f63b78#64) :
    Eventually (step1 exe)
      (fun st => bitSaved st.data = bitSaved s ∧ st.pc = (exe).addrOf 59 ∧
        st.data.regs.r10.toBitVec = (crcByte c b).zeroExtend 64)
      ⟨s, (exe).addrOf 9⟩ := by
  refine eventually_trans _ _ _ _ (mix_exec s c b tail p R hl hm hsi hc) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, hv⟩
  have poly : t.regs.r9.toBitVec = 0x82f63b78#64 :=
    (congrArg (fun v => v.regs.r9.toBitVec) hk).trans hp
  refine eventually_weaken _ _ _ _ ?_ (bits_exec 8 (by decide) t _ hv poly)
  rintro st ⟨hkeep, hpc, hvalue⟩
  exact ⟨hkeep.trans hk, hpc, hvalue⟩

end
end SnappyAsm.X64.Frame.Crc
