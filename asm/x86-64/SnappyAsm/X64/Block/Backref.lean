import SnappyAsm.X64.Block.ShortCopy
import SnappyAsm.X64.Block.RepeatCopy

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- All offset classes refine the same sequential overlapping-copy specification. -/
theorem backref_exec (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (offsetBound : offset < 2 ^ 64)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 184⟩ := by
  have hn : s.regs.rcx.toNat = offset := by
    change s.regs.rcx.toBitVec.toNat = offset
    rw [distance, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound]
  refine eventually_trans _ _ _ _ (copy_select s) ?_
  rintro st ⟨f, rfl⟩
  by_cases one : offset = 1
  · clear hn
    subst offset
    have reg : s.regs.rcx = 1 := UInt64.toBitVec_inj.mp distance
    have target : copyTarget s.regs.rcx = 258 := by rw [reg]; rfl
    rw [target]
    exact repeat_copy count {s with status := f} head tail q R (by omega) room bound
      output remaining hm
  · have reg : s.regs.rcx ≠ 1 := by
      intro equal
      have h := congrArg UInt64.toNat equal
      rw [hn] at h
      exact one h
    by_cases small : offset < 8
    · have target : copyTarget s.regs.rcx = 189 := by
        simp only [copyTarget, reg, hn, small, ↓reduceIte]
      rw [target]
      exact short_copy count {s with status := f} head tail q R offset valid small room bound
        output distance remaining hm
    · have target : copyTarget s.regs.rcx = 238 := by
        simp only [copyTarget, reg, hn, small, ↓reduceIte]
      rw [target]
      exact eventually_weaken _ _ _ _ (fun _ h => h.result)
        (backref_words count {s with status := f} head tail q R offset valid (by omega)
          room bound output distance remaining hm)

end
end SnappyAsm.X64.Block
