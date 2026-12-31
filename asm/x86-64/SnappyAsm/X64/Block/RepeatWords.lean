import SnappyAsm.X64.Block.RepeatTail

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem repeat_words (count : Nat) (s : MachineData) (head tail : List UInt8) (byte : UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (nonempty : 0 < head.length)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (value : s.regs.rax.toBitVec = broadcastByte byte)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (RepeatPost s head tail q R byte count)
      ⟨s, (exe).addrOf 269⟩ := by
  induction count using Nat.strongRecOn generalizing s head tail with
  | ind count ih =>
    have hn : s.regs.r11.toNat = count := by
      change s.regs.r11.toBitVec.toNat = count
      rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine eventually_trans _ _ _ _ (repeat_word_guard s) ?_
    rintro ⟨t, pc⟩ ⟨f, state, target⟩
    cases state
    rw [hn] at target
    by_cases small : count < 8
    · rw [ite_eq_left small] at target
      dsimp only at target
      subst pc
      exact repeat_tail count {s with status := f} head tail byte q R nonempty room bound
        output value remaining hm
    · rw [ite_eq_right small] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (repeat_word {s with status := f} head tail byte q R (by omega) bound output value hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, rfl, memory, out, rest⟩
      have dest : u.regs.r8.toBitVec = q + .ofNat 64 (head ++ List.replicate 8 byte).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append, List.length_replicate]
      have rem : u.regs.r11.toBitVec = .ofNat 64 (count - 8) := by
        rw [rest, remaining]
        exact BitVec.ofNat_sub_ofNat_of_le count 8 (by decide) (by omega)
      have value' : u.regs.rax.toBitVec = broadcastByte byte :=
        (congrArg (fun v => v.regs.rax.toBitVec) saved).trans value
      refine eventually_weaken _ _ _ _ ?_
        (ih (count - 8) (by omega) u (head ++ List.replicate 8 byte) (tail.drop 8)
          (by simp only [List.length_append, List.length_replicate]; omega)
          (by simp only [List.length_drop]; omega)
          (by simp only [List.length_append, List.length_replicate, List.length_drop]; omega)
          dest value' rem memory)
      rintro st ⟨keep, pc, memory, out, zero⟩
      refine ⟨keep.trans saved, pc, ?_, ?_, zero⟩
      · have total : 8 + (count - 8) = count := by omega
        have joined : (head ++ List.replicate 8 byte) ++ List.replicate (count - 8) byte =
            head ++ List.replicate count byte := by
          rw [List.append_assoc, List.replicate_append_replicate, total]
        simpa only [joined, List.drop_drop, total] using memory
      · have total : head.length + 8 + (count - 8) = head.length + count := by omega
        simpa only [List.length_append, List.length_replicate, total] using out

end
end SnappyAsm.X64.Block
