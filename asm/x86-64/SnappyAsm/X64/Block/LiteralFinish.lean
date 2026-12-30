import SnappyAsm.X64.Block.LiteralOverlap

namespace SnappyAsm.X64.Block
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_finish (count : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat) (small : count < 16)
    (inRoom : offset + count ≤ B.length) (outRoom : count ≤ tail.length)
    (inBound : B.length < 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (LiteralCopyPost s B head tail p q R offset count)
      ⟨s, (exe).addrOf 302⟩ := by
  have hn : s.regs.r11.toNat = count := by
    change s.regs.r11.toBitVec.toNat = count
    rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f1 hz hc
  refine jb_step 313 rfl rfl hc ?_ ?_
  · intro h8
    change s.regs.r11.toNat < 8 at h8
    rw [hn] at h8
    refine label_step rfl ?_
    refine cmp_const_step rfl rfl rfl ?_
    intro f2 hz hc
    refine jb_step 136 rfl rfl hc ?_ ?_
    · intro h4
      exact literal_tail count {s with status := f2} B head tail p q R offset
        inRoom outRoom inBound outBound input output remaining hm
    · intro h4
      change ¬ s.regs.r11.toNat < 4 at h4
      rw [hn] at h4
      exact literal_overlap4 count {s with status := f2} B head tail p q R offset
        (by omega) (by omega) inRoom outRoom inBound outBound input output remaining hm
  · intro h8
    change ¬ s.regs.r11.toNat < 8 at h8
    rw [hn] at h8
    exact literal_overlap8 count {s with status := f1} B head tail p q R offset
      (by omega) (by omega) inRoom outRoom inBound outBound input output remaining hm

end
end SnappyAsm.X64.Block
