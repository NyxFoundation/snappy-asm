import SnappyAsm.X64.Frame.Crc.Byte

namespace SnappyAsm.X64.Frame.Crc
open Kraken (WellFormedLayout)

def loopSaved (s : MachineData) : MachineData :=
  { s with regs := { s.regs with rax := 0, r10 := 0, rsi := 0, rdx := 0 }
           status := .mk false false false false false false }

theorem loop_of_bit {s t : MachineData} (h : bitSaved t = bitSaved s) :
    loopSaved t = loopSaved s := by
  have hh := congrArg loopSaved h
  exact hh

theorem saved_of_loop {s t : MachineData} (h : loopSaved t = loopSaved s) :
    saved t = saved s := by
  have hh := congrArg saved h
  exact hh

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem gate_exec (s : MachineData) (n : BitVec 64) (hn : s.regs.rdx.toBitVec = n) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (if n = 0#64 then 62 else 9)) ⟨s, (exe).addrOf 6⟩ := by
  refine label_step rfl ?_
  refine test_step rfl hn ?_
  intro f hz
  refine jz_step 62 rfl rfl hz ?_ ?_
  · intro hzero
    exact Eventually.done _ ⟨f, rfl, by simp only [hzero, ↓reduceIte]⟩
  · intro hnonzero
    exact Eventually.done _ ⟨f, rfl, by simp only [hnonzero, ↓reduceIte]⟩

theorem advance_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => loopSaved st.data = loopSaved s ∧ st.pc = (exe).addrOf 6 ∧
        st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 1#64 ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec - 1#64 ∧
        st.data.regs.r10 = s.regs.r10) ⟨s, (exe).addrOf 59⟩ := by
  refine inc_step rfl rfl ?_
  intro f1
  refine dec_step rfl rfl ?_
  intro f2 _
  refine jump_step 6 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end

theorem length_nonzero (n : Nat) (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro hz
  have hn := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at hn
  omega

theorem length_decrement (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end SnappyAsm.X64.Frame.Crc
