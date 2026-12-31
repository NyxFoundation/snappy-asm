import SnappyAsm.X64.Block.ShortSeed

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def periodSaved (s : MachineData) : MachineData :=
  {s with regs := {s.regs with rcx := 0}, status := .mk false false false false false false}

def periodState (s : MachineData) (next : Nat) (f : StatusFlags) : MachineData :=
  {s with regs := {s.regs with rcx := ⟨.ofNat 64 next⟩}, status := f}

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem period_round (s : MachineData) (current offset : Nat) (bound : current + offset < 2 ^ 64)
    (value : s.regs.rcx.toBitVec = .ofNat 64 current)
    (increment : s.regs.rax.toBitVec = .ofNat 64 offset) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = periodState s (current + offset) f ∧
      st.pc = (exe).addrOf (if current + offset < 8 then 234 else 238))
      ⟨s, (exe).addrOf 234⟩ := by
  refine label_step rfl ?_
  refine add_step rfl (show s.regs.get64 .rcx + s.regs.get64 .rax = .ofNat 64 (current + offset)
    by change s.regs.rcx.toBitVec + s.regs.rax.toBitVec = _; rw [value, increment, ← BitVec.ofNat_add]) ?_
  intro f1
  refine cmp_const_step rfl rfl rfl ?_
  intro f2 hz hc
  refine jb_step 234 rfl rfl hc ?_ ?_
  · intro small
    change (BitVec.ofNat 64 (current + offset)).toNat < 8 at small
    have small' : current + offset < 8 := by
      simpa only [Reg64s.set64, Reg64s.get64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using small
    exact Eventually.done _ ⟨f2, rfl, by rw [ite_eq_left small']⟩
  · intro big
    change ¬ (BitVec.ofNat 64 (current + offset)).toNat < 8 at big
    have big' : ¬ current + offset < 8 := by
      simpa only [Reg64s.set64, Reg64s.get64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using big
    exact Eventually.done _ ⟨f2, rfl, by rw [ite_eq_right big']⟩

/-- Adding the original short offset must reach a usable word-sized period. -/
theorem period_loop (s : MachineData) (current offset : Nat)
    (small : current < 8) (short : 0 < offset ∧ offset < 8) (multiple : offset ∣ current)
    (value : s.regs.rcx.toBitVec = .ofNat 64 current)
    (increment : s.regs.rax.toBitVec = .ofNat 64 offset) :
    Eventually (step1 exe) (fun st =>
      periodSaved st.data = periodSaved s ∧ st.pc = (exe).addrOf 238 ∧
      ∃ next, 8 ≤ next ∧ next < 8 + offset ∧ offset ∣ next ∧
        st.data.regs.rcx.toBitVec = .ofNat 64 next)
      ⟨s, (exe).addrOf 234⟩ := by
  refine eventually_trans _ _ _ _
    (period_round s current offset (by omega) value increment) ?_
  rintro ⟨t, pc⟩ ⟨f, state, target⟩
  cases state
  have divisible : offset ∣ current + offset := Nat.dvd_add multiple (Nat.dvd_refl offset)
  by_cases again : current + offset < 8
  · rw [ite_eq_left again] at target
    dsimp only at target
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (period_loop (periodState s (current + offset) f) (current + offset) offset
        again short divisible rfl increment)
    intro st result
    exact result
  · rw [ite_eq_right again] at target
    refine Eventually.done _ ⟨rfl, target, current + offset, by omega, by omega, divisible, rfl⟩
termination_by 8 - current
decreasing_by omega

end
end SnappyAsm.X64.Block
