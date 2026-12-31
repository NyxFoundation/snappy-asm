import SnappyAsm.X64.Block.ShortEngine

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Short-offset copies seed eight exact bytes, then use a proven equivalent
wide period. No speculative output write or weakened failure contract is used. -/
theorem short_copy (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (short : offset < 8)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 189⟩ := by
  have hn : s.regs.r11.toNat = count := by
    change s.regs.r11.toBitVec.toNat = count
    rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine eventually_trans _ _ _ _ (short_guard s) ?_
  rintro ⟨t, pc⟩ ⟨f, state, target⟩
  cases state
  rw [hn] at target
  by_cases small : count < 8
  · rw [ite_eq_left small] at target
    dsimp only at target
    subst pc
    exact eventually_weaken _ _ _ _ (fun _ h => h.result)
      (backref_tail count {s with status := f} head tail q R offset valid room bound
        output distance remaining hm)
  · rw [ite_eq_right small] at target
    dsimp only at target
    subst pc
    refine eventually_trans _ _ _ _
      (short_seed 8 0 (by decide) {s with status := f} head tail q R offset valid
        (by omega) bound output distance hm) ?_
    rintro ⟨u, pc⟩ ⟨seedKeep, target, memory, out, countSame, offsetSame⟩
    change pc = (exe).addrOf 232 at target
    subst pc
    have distance' : u.regs.rcx.toBitVec = .ofNat 64 offset := by rw [offsetSame]; exact distance
    refine eventually_trans _ _ _ _ (short_widen u offset ⟨valid.1, short⟩ distance') ?_
    rintro ⟨v, pc⟩ ⟨wideKeep, mem, rfl, outSame, rem, period, wide, limit, multiple, value⟩
    have newValid : 0 < period ∧ period ≤ (copyBack 8 head offset valid).length := by
      rw [copyBack_length]; omega
    have memory' : v.dmem =⋆ Eq
        ((copyBack 8 head offset valid ++ tail.drop 8).At q) ⋆ R := by rw [mem]; exact memory
    have dest : v.regs.r8.toBitVec = q + .ofNat 64 (copyBack 8 head offset valid).length := by
      rw [outSame, out, copyBack_length]
    have remaining' : v.regs.r11.toBitVec = .ofNat 64 (count - 8) := by
      rw [rem, countSame, remaining]
      exact BitVec.ofNat_sub_ofNat_of_le count 8 (by decide) (by omega)
    refine eventually_weaken _ _ _ _ ?_
      (backref_words (count - 8) v (copyBack 8 head offset valid) (tail.drop 8) q R period
        newValid wide (by simp only [List.length_drop]; omega)
        (by rw [copyBack_length]; simp only [List.length_drop]; omega)
        dest value remaining' memory')
    rintro st ⟨keep, pc, memory, out, zero, _⟩
    refine ⟨keep.trans (wideKeep.trans seedKeep), pc, ?_, ?_, zero⟩
    · rw [copyBack_period 8 (count - 8) head offset period valid (by omega) multiple (by omega),
        List.drop_drop] at memory
      have total : 8 + (count - 8) = count := by omega
      simpa only [total] using memory
    · have total : head.length + 8 + (count - 8) = head.length + count := by omega
      simpa only [copyBack_length, total] using out

end
end SnappyAsm.X64.Block
