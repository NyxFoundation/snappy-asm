import SnappyAsm.X64.Block.LiteralSelect

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem littleEndian_three (bytes : List UInt8) (room : 3 ≤ bytes.length) :
    littleEndian (bytes.take 3) = littleEndian (bytes.take 2) + 65536 * bytes[2].toNat := by
  match bytes with
  | a :: b :: c :: rest => simp [littleEndian]; omega
  | [] | [_] | [_, _] => simp at room

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def LiteralReadPost (s : MachineData) (B : List UInt8) (offset count : Nat)
    (st : MachineState) : Prop :=
  Length.varintSaved st.data = Length.varintSaved s ∧ st.pc = (exe).addrOf 95 ∧
  st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + .ofNat 64 count ∧
  st.data.regs.r11.toBitVec = .ofNat 64 (littleEndian ((B.drop offset).take count))

theorem literal_read1 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset + 1 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (LiteralReadPost s B offset 1) ⟨s, (exe).addrOf 81⟩ := by
  refine label_step rfl ?_
  refine load_byte_step offset rfl hm (by omega) bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine inc_step rfl rfl ?_
  intro f
  refine jump_step 95 rfl rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_⟩
  have bytes : (B.drop offset).take 1 = [B[offset]] := by
    rw [List.drop_eq_getElem_cons (by omega : offset < B.length)]; rfl
  simp only [bytes, littleEndian, Nat.mul_zero, Nat.add_zero]
  rfl

theorem literal_read2 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset + 2 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (LiteralReadPost s B offset 2) ⟨s, (exe).addrOf 85⟩ := by
  refine label_step rfl ?_
  refine load_half_step offset rfl hm room bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine add_const_step rfl rfl ?_
  intro f
  refine jump_step 95 rfl rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_⟩
  exact half_value _ (slice_length B offset 2 room)

theorem literal_read4 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset + 4 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (LiteralReadPost s B offset 4) ⟨s, (exe).addrOf 78⟩ := by
  refine load_dword_step offset rfl hm room bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine add_const_step rfl rfl ?_
  intro f
  refine jump_step 95 rfl rfl ?_
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_⟩
  exact dword_value _ (slice_length B offset 4 room)

theorem literal_read3 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset + 3 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (LiteralReadPost s B offset 3) ⟨s, (exe).addrOf 89⟩ := by
  refine label_step rfl ?_
  refine load_half_step offset rfl hm (by omega) bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine load_byte_step (offset + 2) rfl hm (by omega) bound
    (by change s.regs.rsi.toBitVec + 2#64 = _; rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
  refine Frame.shl16_step rfl ?_
  intro f1
  refine or_step rfl ?_
  intro f2
  refine add_const_step rfl rfl ?_
  intro f3
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_⟩
  change ((BitVec.ofInt 16 (Int.ofBytes ((B.drop offset).take 2))).zeroExtend 64 |||
    (BitVec.ofNat 64 B[offset + 2].toNat <<< 16)) = _
  rw [half_value _ (slice_length B offset 2 (by omega))]
  have hb : littleEndian ((B.drop offset).take 2) < 2 ^ 16 := by
    have h := littleEndian_bound ((B.drop offset).take 2)
    simpa only [slice_length B offset 2 (by omega)] using h
  rw [Length.append_digit _ _ 16 hb]
  have h := littleEndian_three (B.drop offset) (by simp only [List.length_drop]; omega)
  simp only [List.getElem_drop] at h
  rw [h, Nat.mul_comm 65536]

end
end SnappyAsm.X64.Block
