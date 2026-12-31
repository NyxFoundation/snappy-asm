import SnappyAsm.X64.Block.BackrefTail
import SnappyAsm.X64.Block.Overlap

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem backref_overlap8 (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (wide : 8 ≤ offset)
    (small : 8 ≤ count) (cover : count ≤ 16) (room : count ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefCopyPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 327⟩ := by
  let data := copyPattern head offset count valid
  have dataLen : data.length = count := List.length_ofFn
  have firstLen : (data.take 8).length = 8 := by simp only [List.length_take, dataLen]; omega
  have lastLen : (data.drop (count - 8)).length = 8 := by simp only [List.length_drop, dataLen]; omega
  have first : (head.drop (head.length - offset)).take 8 = data.take 8 := by
    apply List.append_cancel_left (as := head)
    rw [← copyBack_chunk 8 head offset valid wide, copyBack_pattern,
      copyPattern_take head offset count 8 valid small]
  have firstRoom : head.length + (data.take 8).length ≤ (head ++ tail).length := by
    simp only [firstLen, List.length_append]; omega
  have outLen := replaceSlice_length (head ++ tail) (data.take 8) head.length firstRoom
  have firstOutput : replaceSlice (head ++ tail) (data.take 8) head.length =
      copyBack 8 head offset valid ++ tail.drop 8 := by
    rw [replaceSlice_append head tail _ (by omega), firstLen,
      copyPattern_take head offset count 8 valid small, ← copyBack_pattern]
  have last : ((replaceSlice (head ++ tail) (data.take 8) head.length).drop
      (head.length + (count - 8) - offset)).take 8 = data.drop (count - 8) := by
    rw [firstOutput, prefix_slice _ _ _ _ (by rw [copyBack_length]; omega)]
    exact overlap_source head offset count 8 valid wide small cover
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine load_word_step (head.length - offset) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) ?_ ?_
  · change s.regs.r8.toBitVec - s.regs.rcx.toBitVec + 0#64 = _
    rw [BitVec.add_zero, output, distance, address_sub q _ _ valid.2]
  rw [prefix_slice head tail _ _ (by omega), first]
  refine store_word_step head.length (data.take 8) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) firstLen
    (by change s.regs.r8.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using output)
    rfl ?_
  intro m stored
  refine add_step rfl rfl ?_
  intro f2
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f3
  refine load_word_step (head.length + (count - 8) - offset) rfl stored
    (by rw [outLen, List.length_append]; omega)
    (by rw [outLen, List.length_append]; exact bound) ?_ ?_
  · change (s.regs.r8.toBitVec + s.regs.r11.toBitVec - s.regs.rcx.toBitVec) + (-8#64) = _
    rw [output, remaining, distance, BitVec.add_assoc q, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change (q + .ofNat 64 (head.length + count) - .ofNat 64 offset) - .ofNat 64 8 = _
    rw [address_sub q _ _ (by omega), address_sub q _ _ (by omega)]
    congr 2
    omega
  rw [last]
  refine store_word_step (head.length + (count - 8)) (data.drop (count - 8)) rfl stored
    (by rw [outLen, List.length_append]; omega)
    (by rw [outLen, List.length_append]; exact bound) lastLen ?_ rfl ?_
  · change s.regs.r8.toBitVec + s.regs.r11.toBitVec + (-8#64) = _
    rw [output, remaining, BitVec.add_assoc q, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change q + .ofNat 64 (head.length + count) - .ofNat 64 8 = _
    rw [address_sub q _ _ (by omega)]
    congr 2
    omega
  intro m' stored'
  rw [← dataLen, overlap_writes head tail data 8 (by omega) (by omega) (by omega), dataLen] at stored'
  change (m' =⋆ Eq ((head ++ copyPattern head offset count valid ++ tail.drop count).At q) ⋆ R) at stored'
  rw [← copyBack_pattern] at stored'
  refine const_step rfl rfl ?_
  refine jump_step 417 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨rfl, rfl, stored', ?_, rfl, rfl⟩
  rw [output, remaining, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem backref_overlap4 (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (wide : 4 ≤ offset)
    (small : 4 ≤ count) (cover : count ≤ 8) (room : count ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefCopyPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 341⟩ := by
  let data := copyPattern head offset count valid
  have dataLen : data.length = count := List.length_ofFn
  have firstLen : (data.take 4).length = 4 := by simp only [List.length_take, dataLen]; omega
  have lastLen : (data.drop (count - 4)).length = 4 := by simp only [List.length_drop, dataLen]; omega
  have first : (head.drop (head.length - offset)).take 4 = data.take 4 := by
    apply List.append_cancel_left (as := head)
    rw [← copyBack_chunk 4 head offset valid wide, copyBack_pattern,
      copyPattern_take head offset count 4 valid small]
  have firstRoom : head.length + (data.take 4).length ≤ (head ++ tail).length := by
    simp only [firstLen, List.length_append]; omega
  have outLen := replaceSlice_length (head ++ tail) (data.take 4) head.length firstRoom
  have firstOutput : replaceSlice (head ++ tail) (data.take 4) head.length =
      copyBack 4 head offset valid ++ tail.drop 4 := by
    rw [replaceSlice_append head tail _ (by omega), firstLen,
      copyPattern_take head offset count 4 valid small, ← copyBack_pattern]
  have last : ((replaceSlice (head ++ tail) (data.take 4) head.length).drop
      (head.length + (count - 4) - offset)).take 4 = data.drop (count - 4) := by
    rw [firstOutput, prefix_slice _ _ _ _ (by rw [copyBack_length]; omega)]
    exact overlap_source head offset count 4 valid wide small cover
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine load_dword_step (head.length - offset) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) ?_ ?_
  · change s.regs.r8.toBitVec - s.regs.rcx.toBitVec + 0#64 = _
    rw [BitVec.add_zero, output, distance, address_sub q _ _ valid.2]
  rw [prefix_slice head tail _ _ (by omega), first]
  refine store_dword_step head.length (data.take 4) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) firstLen
    (by change s.regs.r8.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using output)
    (loaded_low_dword _ _) ?_
  intro m stored
  refine add_step rfl rfl ?_
  intro f2
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f3
  refine load_dword_step (head.length + (count - 4) - offset) rfl stored
    (by rw [outLen, List.length_append]; omega)
    (by rw [outLen, List.length_append]; exact bound) ?_ ?_
  · change (s.regs.r8.toBitVec + s.regs.r11.toBitVec - s.regs.rcx.toBitVec) + (-4#64) = _
    rw [output, remaining, distance, BitVec.add_assoc q, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change (q + .ofNat 64 (head.length + count) - .ofNat 64 offset) - .ofNat 64 4 = _
    rw [address_sub q _ _ (by omega), address_sub q _ _ (by omega)]
    congr 2
    omega
  rw [last]
  refine store_dword_step (head.length + (count - 4)) (data.drop (count - 4)) rfl stored
    (by rw [outLen, List.length_append]; omega)
    (by rw [outLen, List.length_append]; exact bound) lastLen ?_ (loaded_low_dword _ _) ?_
  · change s.regs.r8.toBitVec + s.regs.r11.toBitVec + (-4#64) = _
    rw [output, remaining, BitVec.add_assoc q, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change q + .ofNat 64 (head.length + count) - .ofNat 64 4 = _
    rw [address_sub q _ _ (by omega)]
    congr 2
    omega
  intro m' stored'
  rw [← dataLen, overlap_writes head tail data 4 (by omega) (by omega) (by omega), dataLen] at stored'
  change (m' =⋆ Eq ((head ++ copyPattern head offset count valid ++ tail.drop count).At q) ⋆ R) at stored'
  rw [← copyBack_pattern] at stored'
  refine const_step rfl rfl ?_
  refine jump_step 417 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨rfl, rfl, stored', ?_, rfl, rfl⟩
  rw [output, remaining, BitVec.add_assoc, ← BitVec.ofNat_add]

end
end SnappyAsm.X64.Block
