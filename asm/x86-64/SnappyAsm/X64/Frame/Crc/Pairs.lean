import SnappyAsm.X64.Frame.Crc.Pair

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

def pairsStart (n : Nat) : Nat := if n = 0 then 55 else 9 + 6 * (8 - n)

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem pairs_exec (n : Nat) (hn : n ≤ 8) (s : MachineData) (p : BitVec 64)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ Eq (crcTableBytes.At p) ⋆ R)
    (hp : s.regs.r8.toBitVec = p) (a b : BitVec 32)
    (ha : s.regs.r10.toBitVec = a.zeroExtend 64)
    (hb : s.regs.r9.toBitVec = b.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => workSaved st.data = workSaved s ∧ st.pc = (exe).addrOf 55 ∧
        st.data.regs.r10.toBitVec =
          (a ^^^ wordSlice 8 n s.regs.rax.toBitVec).zeroExtend 64 ∧
        st.data.regs.r9.toBitVec =
          (b ^^^ wordSlice 0 n s.regs.rdx.toBitVec).zeroExtend 64)
      ⟨s, (exe).addrOf (pairsStart n)⟩ := by
  induction n generalizing s a b with
  | zero =>
    exact Eventually.done _ ⟨rfl, rfl, by simpa [wordSlice] using ha,
      by simpa [wordSlice] using hb⟩
  | succ n ih =>
    change Eventually (step1 exe) _ ⟨s, (exe).addrOf (9 + 6 * (8 - (n + 1)))⟩
    refine eventually_trans _ _ _ _ (pair4_exec (8 - (n + 1)) (by omega) s p R hm hp) ?_
    rintro ⟨t, pc⟩ ⟨hk, hpc, hra, hrd, h10, h9⟩
    have i1 : 15 - (8 - (n + 1)) = 8 + n := by omega
    have i2 : 7 - (8 - (n + 1)) = n := by omega
    simp only [ha, hb, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, i1, i2] at h10 h9
    cases n with
    | zero =>
      refine Eventually.done _ ⟨hk, hpc, ?_, ?_⟩
      · simpa [wordSlice] using h10
      · simpa [wordSlice] using h9
    | succ n =>
      dsimp only at hpc
      subst pc
      refine eventually_trans _ _ _ _ (shift_pair_exec (8 - (n + 1 + 1)) (by omega) t) ?_
      rintro ⟨u, pc⟩ ⟨hu, hpc, hua, hud, hu10, hu9⟩
      dsimp only at hua hud hra hrd
      have keep := hu.trans hk
      have mem : u.dmem = s.dmem := by
        have h := congrArg MachineData.dmem keep
        exact h
      have ptr : u.regs.r8.toBitVec = p :=
        (congrArg (fun v => v.regs.r8.toBitVec) keep).trans hp
      have next : 15 + 6 * (8 - (n + 1 + 1)) = pairsStart (n + 1) := by
        simp only [pairsStart, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
        omega
      rw [next] at hpc
      dsimp only at hpc
      subst pc
      refine eventually_weaken _ _ _ _ ?_ (ih (by omega) u (mem ▸ hm) ptr _ _
        ((congrArg UInt64.toBitVec hu10).trans h10)
        ((congrArg UInt64.toBitVec hu9).trans h9))
      rintro st ⟨hkeep, hpc, hvalue1, hvalue2⟩
      refine ⟨hkeep.trans keep, hpc, ?_, ?_⟩
      · simpa only [hua, hra, wordSlice, BitVec.xor_assoc] using hvalue1
      · simpa only [hud, hrd, wordSlice, Nat.zero_add, BitVec.xor_assoc] using hvalue2

end
end SnappyAsm.X64.Frame.Crc
