import SnappyAsm.X64.Block.LiteralTail
import SnappyAsm.X64.Block.Overlap

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_overlap8 (count : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (small : 8 ≤ count) (cover : count ≤ 16)
    (inRoom : offset + count ≤ B.length) (outRoom : count ≤ tail.length)
    (inBound : B.length < 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (LiteralCopyPost s B head tail p q R offset count)
      ⟨s, (exe).addrOf 305⟩ := by
  let data := (B.drop offset).take count
  have dataLen : data.length = count := slice_length B offset count inRoom
  have first : (B.drop offset).take 8 = data.take 8 := by
    simp only [data, List.take_take, Nat.min_eq_left small]
  have last : (B.drop (offset + (count - 8))).take 8 = data.drop (count - 8) := by
    simp only [data, List.drop_take, List.drop_drop]
    congr 1
    omega
  have firstLen : (data.take 8).length = 8 := by simp only [List.length_take, dataLen]; omega
  have lastLen : (data.drop (count - 8)).length = 8 := by simp only [List.length_drop, dataLen]; omega
  have firstRoom : head.length + (data.take 8).length ≤ (head ++ tail).length := by
    simp only [firstLen, List.length_append]; omega
  have outLen := replaceSlice_length (head ++ tail) (data.take 8) head.length firstRoom
  refine load_word_step offset rfl hm (by omega) (by omega)
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using input) ?_
  refine store_word_step head.length ((B.drop offset).take 8) rfl (swap hm)
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using outBound) (slice_length B offset 8 (by omega))
    (by change s.regs.r8.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using output)
    rfl ?_
  intro m stored
  rw [first] at stored
  refine add_step rfl rfl ?_
  intro f1
  refine add_step rfl rfl ?_
  intro f2
  refine load_word_step (offset + (count - 8)) rfl (swap stored) (by omega) (by omega) ?_ ?_
  · change s.regs.rsi.toBitVec + s.regs.r11.toBitVec + (-8#64) = _
    rw [input, remaining, BitVec.add_assoc p, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change p + .ofNat 64 (offset + count) - .ofNat 64 8 = _
    rw [address_sub p _ _ (by omega)]
    congr 2
    omega
  refine store_word_step (head.length + (count - 8))
    ((B.drop (offset + (count - 8))).take 8) rfl stored
    (by rw [outLen, List.length_append]; omega)
    (by rw [outLen, List.length_append]; exact outBound)
    (slice_length B _ 8 (by omega)) ?_ rfl ?_
  · change s.regs.r8.toBitVec + s.regs.r11.toBitVec + (-8#64) = _
    rw [output, remaining, BitVec.add_assoc q, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change q + .ofNat 64 (head.length + count) - .ofNat 64 8 = _
    rw [address_sub q _ _ (by omega)]
    congr 2
    omega
  intro m' stored'
  rw [last, ← dataLen, overlap_writes head tail data 8 (by omega) (by omega) (by omega)] at stored'
  rw [dataLen] at stored'
  refine const_step rfl rfl ?_
  refine jump_step 417 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨rfl, rfl, swap stored', ?_, ?_, rfl⟩
  · rw [input, remaining, BitVec.add_assoc p, ← BitVec.ofNat_add]
  · rw [output, remaining, BitVec.add_assoc q, ← BitVec.ofNat_add]

theorem literal_overlap4 (count : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (small : 4 ≤ count) (cover : count ≤ 8)
    (inRoom : offset + count ≤ B.length) (outRoom : count ≤ tail.length)
    (inBound : B.length < 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (LiteralCopyPost s B head tail p q R offset count)
      ⟨s, (exe).addrOf 316⟩ := by
  let data := (B.drop offset).take count
  have dataLen : data.length = count := slice_length B offset count inRoom
  have first : (B.drop offset).take 4 = data.take 4 := by
    simp only [data, List.take_take, Nat.min_eq_left small]
  have last : (B.drop (offset + (count - 4))).take 4 = data.drop (count - 4) := by
    simp only [data, List.drop_take, List.drop_drop]
    congr 1
    omega
  have firstLen : (data.take 4).length = 4 := by simp only [List.length_take, dataLen]; omega
  have lastLen : (data.drop (count - 4)).length = 4 := by simp only [List.length_drop, dataLen]; omega
  have firstRoom : head.length + (data.take 4).length ≤ (head ++ tail).length := by
    simp only [firstLen, List.length_append]; omega
  have outLen := replaceSlice_length (head ++ tail) (data.take 4) head.length firstRoom
  refine load_dword_step offset rfl hm (by omega) (by omega)
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using input) ?_
  refine store_dword_step head.length ((B.drop offset).take 4) rfl (swap hm)
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using outBound) (slice_length B offset 4 (by omega))
    (by change s.regs.r8.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using output)
    (loaded_low_dword _ _) ?_
  intro m stored
  rw [first] at stored
  refine add_step rfl rfl ?_
  intro f1
  refine add_step rfl rfl ?_
  intro f2
  refine load_dword_step (offset + (count - 4)) rfl (swap stored) (by omega) (by omega) ?_ ?_
  · change s.regs.rsi.toBitVec + s.regs.r11.toBitVec + (-4#64) = _
    rw [input, remaining, BitVec.add_assoc p, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change p + .ofNat 64 (offset + count) - .ofNat 64 4 = _
    rw [address_sub p _ _ (by omega)]
    congr 2
    omega
  refine store_dword_step (head.length + (count - 4))
    ((B.drop (offset + (count - 4))).take 4) rfl stored
    (by rw [outLen, List.length_append]; omega)
    (by rw [outLen, List.length_append]; exact outBound)
    (slice_length B _ 4 (by omega)) ?_ (loaded_low_dword _ _) ?_
  · change s.regs.r8.toBitVec + s.regs.r11.toBitVec + (-4#64) = _
    rw [output, remaining, BitVec.add_assoc q, ← BitVec.ofNat_add]
    rw [← BitVec.sub_eq_add_neg]
    change q + .ofNat 64 (head.length + count) - .ofNat 64 4 = _
    rw [address_sub q _ _ (by omega)]
    congr 2
    omega
  intro m' stored'
  rw [last, ← dataLen, overlap_writes head tail data 4 (by omega) (by omega) (by omega)] at stored'
  rw [dataLen] at stored'
  refine const_step rfl rfl ?_
  refine jump_step 417 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨rfl, rfl, swap stored', ?_, ?_, rfl⟩
  · rw [input, remaining, BitVec.add_assoc p, ← BitVec.ofNat_add]
  · rw [output, remaining, BitVec.add_assoc q, ← BitVec.ofNat_add]

end
end SnappyAsm.X64.Block
