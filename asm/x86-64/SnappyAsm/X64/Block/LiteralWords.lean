import SnappyAsm.X64.Block.LiteralWord
import SnappyAsm.X64.Block.LiteralFinish

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem take_segments (B : List UInt8) (offset first second : Nat) :
    (B.drop offset).take first ++ (B.drop (offset + first)).take second =
      (B.drop offset).take (first + second) := by
  rw [List.take_add, List.drop_drop]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_words (count : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (inRoom : offset + count ≤ B.length) (outRoom : count ≤ tail.length)
    (inBound : B.length < 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (LiteralCopyPost s B head tail p q R offset count)
      ⟨s, (exe).addrOf 127⟩ := by
  induction count using Nat.strongRecOn generalizing s head tail offset with
  | ind count ih =>
    have hn : s.regs.r11.toNat = count := by
      change s.regs.r11.toBitVec.toNat = count
      rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine eventually_trans _ _ _ _ (literal_word_guard s) ?_
    rintro ⟨t, pc⟩ ⟨f, state, target⟩
    cases state
    rw [hn] at target
    by_cases small : count < 16
    · rw [ite_eq_left small] at target
      dsimp only at target
      subst pc
      exact literal_finish count {s with status := f} B head tail p q R offset small
        inRoom outRoom inBound outBound input output remaining hm
    · rw [ite_eq_right small] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (literal_word {s with status := f} B head tail p q R offset (by omega)
          (by omega) (by omega) outBound input output hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, rfl, memory, si, out, rest⟩
      have chunk := slice_length B offset 8 (by omega)
      have cursor : u.regs.rsi.toBitVec = p + .ofNat 64 (offset + 8) := by
        rw [si, input, BitVec.add_assoc, ← BitVec.ofNat_add]
      have dest : u.regs.r8.toBitVec = q + .ofNat 64 (head ++ (B.drop offset).take 8).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append, chunk]
      have rem : u.regs.r11.toBitVec = .ofNat 64 (count - 8) := by
        rw [rest, remaining]
        exact BitVec.ofNat_sub_ofNat_of_le count 8 (by decide) (by omega)
      refine eventually_weaken _ _ _ _ ?_
        (ih (count - 8) (by omega) u (head ++ (B.drop offset).take 8) (tail.drop 8)
          (offset + 8) (by omega) (by simp only [List.length_drop]; omega)
          (by simp only [List.length_append, chunk, List.length_drop]; omega)
          cursor dest rem memory)
      rintro st ⟨keep, pc, memory, si, out, zero⟩
      refine ⟨keep.trans saved, pc, ?_, ?_, ?_, zero⟩
      · have total : 8 + (count - 8) = count := by omega
        simpa only [List.append_assoc, ← List.append_assoc ((B.drop offset).take 8),
          take_segments, List.drop_drop, total] using memory
      · have total : offset + 8 + (count - 8) = offset + count := by omega
        simpa only [total] using si
      · have total : head.length + 8 + (count - 8) = head.length + count := by omega
        simpa only [List.length_append, chunk, total] using out

end
end SnappyAsm.X64.Block
