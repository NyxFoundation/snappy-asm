import SnappyAsm.X64.Frame.Crc.Bulk
import SnappyAsm.X64.Frame.Crc.TailByte

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem tail_gate_exec (s : MachineData) (n : BitVec 64) (hn : s.regs.r11.toBitVec = n) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (if n = 0#64 then 71 else 63)) ⟨s, (exe).addrOf 60⟩ := by
  refine label_step rfl ?_
  refine test_step rfl hn ?_
  intro f hz
  refine jz_step 71 rfl rfl hz ?_ ?_
  · intro hzero
    exact Eventually.done _ ⟨f, rfl, by simp only [hzero, ↓reduceIte]⟩
  · intro hnonzero
    exact Eventually.done _ ⟨f, rfl, by simp only [hnonzero, ↓reduceIte]⟩

theorem tail_advance_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => loopSaved st.data = loopSaved s ∧ st.pc = (exe).addrOf 60 ∧
        st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 1#64 ∧
        st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 1#64 ∧
        st.data.regs.r10 = s.regs.r10) ⟨s, (exe).addrOf 68⟩ := by
  refine inc_step rfl rfl ?_
  intro f1
  refine dec_step rfl rfl ?_
  intro f2 _
  refine jump_step 60 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bulk_advance_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => loopSaved st.data = loopSaved s ∧
        st.pc = (exe).addrOf (if (s.regs.r11.toBitVec - 16#64).toNat < 16 then 60 else 3) ∧
        st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 16#64 ∧
        st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 16#64 ∧
        st.data.regs.r10 = s.regs.r10) ⟨s, (exe).addrOf 56⟩ := by
  refine add_const_step rfl rfl ?_
  intro f1
  refine sub_const_step rfl ?_
  intro f2
  refine cmp_const_step rfl rfl rfl ?_
  intro f3 _ hcf
  refine jae_step 3 rfl rfl hcf ?_ ?_
  · intro hge
    change ¬ (s.regs.r11.toBitVec - 16#64).toNat < 16 at hge
    exact Eventually.done _ ⟨rfl, by simp only [hge, ↓reduceIte], rfl, rfl, rfl⟩
  · intro hlt
    change (s.regs.r11.toBitVec - 16#64).toNat < 16 at hlt
    exact Eventually.done _ ⟨rfl, by simp only [hlt, ↓reduceIte], rfl, rfl, rfl⟩

end

theorem count_nonzero (n : Nat) (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro hz
  have hn := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at hn
  omega

theorem count_sub (n k : Nat) (h : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  have hn : n = (n - k) + k := by omega
  conv => lhs; lhs; rw [hn, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end SnappyAsm.X64.Frame.Crc
