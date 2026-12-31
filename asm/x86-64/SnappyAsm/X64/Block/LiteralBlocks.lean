import SnappyAsm.X64.Block.LiteralBlock

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_blocks (count : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (inRoom : offset + count ≤ B.length) (outRoom : count ≤ tail.length)
    (inBound : B.length < 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (LiteralCopyPost s B head tail p q R offset count)
      ⟨s, (exe).addrOf 104⟩ := by
  induction count using Nat.strongRecOn generalizing s head tail offset with
  | ind count ih =>
    have hn : s.regs.r11.toNat = count := by
      change s.regs.r11.toBitVec.toNat = count
      rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine eventually_trans _ _ _ _ (literal_block_guard s) ?_
    rintro ⟨t, pc⟩ ⟨f, state, target⟩
    cases state
    rw [hn] at target
    by_cases small : count < 128
    · rw [ite_eq_left small] at target
      dsimp only at target
      subst pc
      exact literal_words count {s with status := f} B head tail p q R offset
        inRoom outRoom inBound outBound input output remaining hm
    · rw [ite_eq_right small] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (literal_block {s with status := f} B head tail p q R offset (by omega)
          (by omega) (by omega) outBound input output hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, rfl, memory, si, out, rest⟩
      have chunk := slice_length B offset 128 (by omega)
      have cursor : u.regs.rsi.toBitVec = p + .ofNat 64 (offset + 128) := by
        rw [si, input, BitVec.add_assoc, ← BitVec.ofNat_add]
      have dest : u.regs.r8.toBitVec = q + .ofNat 64 (head ++ (B.drop offset).take 128).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append, chunk]
      have rem : u.regs.r11.toBitVec = .ofNat 64 (count - 128) := by
        rw [rest, remaining]
        exact BitVec.ofNat_sub_ofNat_of_le count 128 (by decide) (by omega)
      refine eventually_weaken _ _ _ _ ?_
        (ih (count - 128) (by omega) u (head ++ (B.drop offset).take 128) (tail.drop 128)
          (offset + 128) (by omega) (by simp only [List.length_drop]; omega)
          (by simp only [List.length_append, chunk, List.length_drop]; omega)
          cursor dest rem memory)
      rintro st ⟨keep, pc, memory, si, out, zero⟩
      refine ⟨keep.trans saved, pc, ?_, ?_, ?_, zero⟩
      · have total : 128 + (count - 128) = count := by omega
        simpa only [List.append_assoc, ← List.append_assoc ((B.drop offset).take 128),
          take_segments, List.drop_drop, total] using memory
      · have total : offset + 128 + (count - 128) = offset + count := by omega
        simpa only [total] using si
      · have total : head.length + 128 + (count - 128) = head.length + count := by omega
        simpa only [List.length_append, chunk, total] using out

end
end SnappyAsm.X64.Block
