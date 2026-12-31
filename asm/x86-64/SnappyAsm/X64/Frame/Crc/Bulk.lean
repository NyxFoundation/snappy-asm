import SnappyAsm.X64.Frame.Crc.Pairs

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

theorem qword_bytes (B : List UInt8) (j : Nat) (hj : 8 * j + 8 ≤ B.length) :
    wordBytes (qwordAt B j) = (B.drop (8 * j)).take 8 := by
  have hl : 8 ≤ ((B.drop (8 * j)).take 8).length := by simp; omega
  have h := wordBytes_from_input ((B.drop (8 * j)).take 8) hl
  simpa only [qwordAt, UInt64.ofBytes, UInt64.toBitVec, List.take_take, Nat.min_self] using h

theorem first_two_words (B : List UInt8) (hl : 16 ≤ B.length) :
    wordBytes (qwordAt B 0) ++ wordBytes (qwordAt B 1) = B.take 16 := by
  rw [qword_bytes B 0 (by omega), qword_bytes B 1 (by omega)]
  simpa using (List.take_add (l := B) (i := 8) (j := 8)).symm

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem bulk_head_exec (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R)
    (hl : 16 ≤ B.length) (hu : B.length ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = p) :
    Eventually (step1 exe)
      (fun st => workSaved st.data = workSaved s ∧ st.pc = (exe).addrOf 9 ∧
        st.data.regs.rax.toBitVec = qwordAt B 0 ^^^ s.regs.r10.toBitVec ∧
        st.data.regs.rdx.toBitVec = qwordAt B 1 ∧
        st.data.regs.r10 = 0 ∧ st.data.regs.r9 = 0) ⟨s, (exe).addrOf 3⟩ := by
  refine label_step rfl ?_
  refine load_step 0 rfl hm (by omega) hu ?_ ?_
  · change s.regs.rsi.toBitVec + 0#64 = p + 0#64; rw [hsi]
  refine load_step 1 rfl hm (by omega) hu ?_ ?_
  · change s.regs.rsi.toBitVec + 8#64 = p + 8#64; rw [hsi]
  refine xor_step rfl ?_
  intro f1
  refine xor32_step rfl ?_
  intro f2
  refine xor32_step rfl ?_
  intro f3
  refine Eventually.done _ ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
  · rfl
  · simp [Reg64s.set64, Reg64s.get64]
  · simp [Reg64s.set64, Reg64s.get64]

theorem combine_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => workSaved st.data = workSaved s ∧ st.pc = (exe).addrOf 56 ∧
        st.data.regs.r10.toBitVec = ((s.regs.r10.toBitVec.setWidth 32 ^^^
          s.regs.r9.toBitVec.setWidth 32).zeroExtend 64)) ⟨s, (exe).addrOf 55⟩ := by
  refine xor32_step rfl ?_
  intro f
  exact Eventually.done _ ⟨rfl, rfl, rfl⟩

theorem bulk_exec (s : MachineData) (B : List UInt8) (p table : BitVec 64)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (crcTableBytes.At table) ⋆ R))
    (hl : 16 ≤ B.length) (hu : B.length ≤ 2 ^ 64) (hsi : s.regs.rsi.toBitVec = p)
    (hp : s.regs.r8.toBitVec = table) (c : BitVec 32)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => workSaved st.data = workSaved s ∧ st.pc = (exe).addrOf 56 ∧
        st.data.regs.r10.toBitVec = (crcBytes c (B.take 16)).zeroExtend 64)
      ⟨s, (exe).addrOf 3⟩ := by
  refine eventually_trans _ _ _ _ (bulk_head_exec s B p _ hm hl hu hsi) ?_
  rintro ⟨t, pc⟩ ⟨ht, rfl, ha, hb, h10, h9⟩
  dsimp only at ha hb
  have mem : t.dmem = s.dmem := by
    have h := congrArg MachineData.dmem ht
    exact h
  have ptr : t.regs.r8.toBitVec = table :=
    (congrArg (fun v => v.regs.r8.toBitVec) ht).trans hp
  have htab := mem ▸ hm
  rw [sep_comm_l] at htab
  refine eventually_trans _ _ _ _ (pairs_exec 8 (by decide) t table _ htab ptr 0 0
    (congrArg UInt64.toBitVec h10) (congrArg UInt64.toBitVec h9)) ?_
  rintro ⟨u, pc⟩ ⟨hu, rfl, hu10, hu9⟩
  refine eventually_weaken _ _ _ _ ?_ (combine_exec u)
  rintro st ⟨hk, hpc, hvalue⟩
  refine ⟨hk.trans (hu.trans ht), hpc, ?_⟩
  rw [hu10, hu9, ha, hb, hc] at hvalue
  simp only [BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] at hvalue
  simp at hvalue
  change st.data.regs.r10.toBitVec = (slicing16 c (qwordAt B 0) (qwordAt B 1)).zeroExtend 64 at hvalue
  rw [slicing16_correct, first_two_words B hl] at hvalue
  exact hvalue

end
end SnappyAsm.X64.Frame.Crc
