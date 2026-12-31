import SnappyAsm.X64.Block.BackrefWord
import SnappyAsm.X64.Block.BackrefFinish

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem backref_words (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (wide : 8 ≤ offset)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefCopyPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 238⟩ := by
  induction count using Nat.strongRecOn generalizing s head tail with
  | ind count ih =>
    have hn : s.regs.r11.toNat = count := by
      change s.regs.r11.toBitVec.toNat = count
      rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine eventually_trans _ _ _ _ (backref_word_guard s) ?_
    rintro ⟨t, pc⟩ ⟨f, state, target⟩
    cases state
    rw [hn] at target
    by_cases small : count < 16
    · rw [ite_eq_left small] at target
      dsimp only at target
      subst pc
      exact backref_finish count {s with status := f} head tail q R offset valid wide small room bound
        output distance remaining hm
    · rw [ite_eq_right small] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (backref_word {s with status := f} head tail q R offset valid wide (by omega)
          bound output distance hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, rfl, memory, out, rest, cx⟩
      have dest : u.regs.r8.toBitVec = q + .ofNat 64 (copyBack 8 head offset valid).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add, copyBack_length]
      have rem : u.regs.r11.toBitVec = .ofNat 64 (count - 8) := by
        rw [rest, remaining]
        exact BitVec.ofNat_sub_ofNat_of_le count 8 (by decide) (by omega)
      have distance' : u.regs.rcx.toBitVec = .ofNat 64 offset := by rw [cx]; exact distance
      refine eventually_weaken _ _ _ _ ?_
        (ih (count - 8) (by omega) u (copyBack 8 head offset valid) (tail.drop 8)
          (by rw [copyBack_length]; omega) (by simp only [List.length_drop]; omega)
          (by rw [copyBack_length]; simp only [List.length_drop]; omega)
          dest distance' rem memory)
      rintro st ⟨keep, pc, memory, out, zero, cx'⟩
      refine ⟨keep.trans saved, pc, ?_, ?_, zero, cx'.trans cx⟩
      · have total : 8 + (count - 8) = count := by omega
        simpa only [← copyBack_add, List.drop_drop, total] using memory
      · have total : head.length + 8 + (count - 8) = head.length + count := by omega
        simpa only [copyBack_length, total] using out

end
end SnappyAsm.X64.Block
