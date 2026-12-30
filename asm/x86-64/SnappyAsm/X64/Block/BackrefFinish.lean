import SnappyAsm.X64.Block.BackrefOverlap

namespace SnappyAsm.X64.Block
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem backref_finish (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (wide : 8 ≤ offset) (small : count < 16)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefCopyPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 324⟩ := by
  have hn : s.regs.r11.toNat = count := by
    change s.regs.r11.toBitVec.toNat = count
    rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f1 hz hc
  refine jb_step 338 rfl rfl hc ?_ ?_
  · intro h8
    change s.regs.r11.toNat < 8 at h8
    rw [hn] at h8
    refine label_step rfl ?_
    refine cmp_const_step rfl rfl rfl ?_
    intro f2 hz hc
    refine jb_step 248 rfl rfl hc ?_ ?_
    · intro h4
      exact backref_tail count {s with status := f2} head tail q R offset valid room bound
        output distance remaining hm
    · intro h4
      change ¬ s.regs.r11.toNat < 4 at h4
      rw [hn] at h4
      exact backref_overlap4 count {s with status := f2} head tail q R offset valid (by omega)
        (by omega) (by omega) room bound output distance remaining hm
  · intro h8
    change ¬ s.regs.r11.toNat < 8 at h8
    rw [hn] at h8
    exact backref_overlap8 count {s with status := f1} head tail q R offset valid wide
      (by omega) (by omega) room bound output distance remaining hm

end
end SnappyAsm.X64.Block
