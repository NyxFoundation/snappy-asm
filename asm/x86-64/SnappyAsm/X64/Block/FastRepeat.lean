import SnappyAsm.X64.Block.FastCopy
import SnappyAsm.Spec.Block.CopyChunks

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem setX_scratch (z : RegZmms) (v : BitVec 128) :
    {Frame.CrcFold.setX z .mm0 v with zmm0 := zmmZero} = {z with zmm0 := zmmZero} := by
  delta Frame.CrcFold.setX
  rfl

theorem littleEndian_replicate (count : Nat) (byte : UInt8) :
    255 * littleEndian (List.replicate count byte) + byte.toNat = 256 ^ count * byte.toNat := by
  induction count with
  | zero => simp [littleEndian]
  | succ count ih =>
    rw [List.replicate_succ, littleEndian, Nat.pow_succ, Nat.mul_right_comm, ← ih]
    omega

private theorem broadcast_nat (byte run : Nat) (small : byte < 256)
    (value : 255 * run + byte = 256 ^ 16 * byte) :
    72340172838076673 * byte % 2 ^ 64 = 72340172838076673 * byte ∧
      2 ^ 64 * (72340172838076673 * byte) + 72340172838076673 * byte = run % 2 ^ 128 := by
  omega

/-- One byte in all sixteen places: a multiplication, then the low half twice. -/
theorem broadcast_vector (byte : UInt8) (ones : BitVec 64)
    (constant : ones.toNat = 72340172838076673) :
    BitVec.unpack (w := .W128) .W64 false
      ((BitVec.ofNat 64 byte.toNat * ones).setWidth 128)
      ((BitVec.ofNat 64 byte.toNat * ones).setWidth 128) =
    BitVec.ofInt 128 (Int.ofBytes (List.replicate 16 byte)) := by
  have small := byte.toNat_lt
  have values := broadcast_nat byte.toNat _ small (littleEndian_replicate 16 byte)
  have word : (ones * BitVec.ofNat 64 byte.toNat).toNat = 72340172838076673 * byte.toNat := by
    rw [BitVec.toNat_mul, constant, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
    exact values.1
  rw [BitVec.mul_comm, Frame.CrcFold.unpack_eq, bytes_nat, BitVec.ofInt_natCast]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize ones * BitVec.ofNat 64 byte.toNat = v at word
  have low : (v.setWidth 128).extractLsb' 0 64 = v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
    have := v.isLt
    omega
  apply BitVec.eq_of_toNat_eq
  rw [low, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt, Nat.shiftLeft_eq,
    Nat.mul_comm, word, BitVec.toNat_ofNat]
  exact values.2

theorem ones_nat : (Int64.toBitVec 0x0101010101010101).toNat = 72340172838076673 := by decide

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The constant is only known by its value from here on. -/
theorem load_ones (s : MachineData) {post : MachineState → Prop}
    (next : ∀ ones : BitVec 64, ones.toNat = 72340172838076673 →
      Eventually (step1 exe) post
        ⟨{s with regs := s.regs.set64 .rcx ones}, (exe).addrOf 475⟩) :
    Eventually (step1 exe) post ⟨s, (exe).addrOf 474⟩ := by
  refine Frame.CrcFold.immediate_step rfl ?_
  exact next _ ones_nat

theorem repeat_stores (s : MachineData) (head tail : List UInt8) (byte : UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (room : 64 ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (value : Frame.CrcFold.getX s.zmms .mm0 =
      BitVec.ofInt 128 (Int.ofBytes (List.replicate 16 byte)))
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st => st.pc = (exe).addrOf 463 ∧ ∃ m, st.data = {s with dmem := m} ∧
      (m =⋆ Eq ((written head (List.replicate 64 byte) tail 64).At q) ⋆ R))
      ⟨s, (exe).addrOf 478⟩ := by
  let data := List.replicate 64 byte
  have sized : data.length = 64 := List.length_replicate
  have chunk (k : Nat) (small : k < 4) : (data.drop (16 * k)).take 16 = List.replicate 16 byte := by
    simp only [data, List.drop_replicate, List.take_replicate]
    congr 1; omega
  have sizes (k : Nat) (small : k ≤ 4) := written_length head data tail (16 * k) (by omega) (by omega)
  have next (k : Nat) (small : k < 4) := written_next head data tail (16 * k) (by omega) (by omega)
  have place (k : Nat) : s.regs.r8.toBitVec + .ofNat 64 (16 * k) =
      q + .ofNat 64 (head.length + 16 * k) := by
    rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]
  have start : head ++ tail = written head data tail (16 * 0) := by simp [written]
  rw [start] at hm
  have one (k : Nat) (small : k < 4) (m : Mem 64)
      (code : program[478 + k]? = some (Frame.CrcFold.sse
        (.movdqu (.mem (at_ .r8 (.ofNat (16 * k)))) (Frame.CrcFold.xmm .mm0))))
      (hm : m =⋆ Eq ((written head data tail (16 * k)).At q) ⋆ R)
      {post : MachineState → Prop}
      (then_ : ∀ m', (m' =⋆ Eq ((written head data tail (16 * (k + 1))).At q) ⋆ R) →
        Eventually (step1 exe) post ⟨{s with dmem := m'}, (exe).addrOf (478 + k + 1)⟩) :
      Eventually (step1 exe) post ⟨{s with dmem := m}, (exe).addrOf (478 + k)⟩ := by
    refine Frame.CrcFold.store_step (s := {s with dmem := m}) (head.length + 16 * k)
      (List.replicate 16 byte) code hm (by have := sizes k (by omega); omega)
      (by have := sizes k (by omega); omega) List.length_replicate (place k) value ?_
    intro m' stored
    rw [← chunk k small, next k small] at stored
    exact then_ m' stored
  refine one 0 (by omega) s.dmem rfl hm fun m1 h1 => ?_
  refine one 1 (by omega) m1 rfl h1 fun m2 h2 => ?_
  refine one 2 (by omega) m2 rfl h2 fun m3 h3 => ?_
  refine one 3 (by omega) m3 rfl h3 fun m4 h4 => ?_
  refine jump_step (s := {s with dmem := m4}) (g := s.regs) (f := s.status) (m := m4) 463 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, m4, rfl, h4⟩

theorem fast_repeat (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (room : offset + 80 ≤ B.length)
    (left : 80 ≤ declared - head.length)
    (outRoom : declared - head.length ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (fields : FastFields s p offset B[offset].toNat (littleEndian ((B.drop (offset + 1)).take 4)))
    (near : fastOffset B[offset].toNat (littleEndian ((B.drop (offset + 1)).take 4)) < 16)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st => FastPost s B head tail p q R declared offset st ∨
      ∃ f, st = ⟨{s with status := f}, (exe).addrOf 483⟩)
      ⟨s, (exe).addrOf 468⟩ := by
  have split : B.drop offset = B[offset] :: B.drop (offset + 1) := List.drop_eq_getElem_cons _
  have most := tagFields_length B[offset].toNat B[offset].toNat_lt
  generalize wordName : littleEndian ((B.drop (offset + 1)).take 4) = word at *
  refine label_step rfl ?_
  refine cmp_const_step rfl fields.distance rfl ?_
  intro f1 hz _
  refine jnz_step 483 rfl rfl hz ?_ ?_
  · intro _; exact Eventually.done _ (.inr ⟨f1, rfl⟩)
  intro isOne
  have one : fastOffset B[offset].toNat word = 1 := by
    have h := congrArg BitVec.toNat isOne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  refine cmp_step rfl rfl rfl ?_
  intro f2 hz _
  refine jz_step 49 rfl rfl hz ?_ ?_
  · intro _
    exact Eventually.done _ (.inl ⟨rfl, .inl ⟨rfl, rfl, regs.cursor, regs.finish, regs.output,
      regs.base, regs.remaining⟩⟩)
  intro different
  have some_ : 0 < head.length := by
    apply Nat.pos_of_ne_zero
    intro none
    apply different
    change s.regs.r8.toBitVec = s.regs.r9.toBitVec
    rw [regs.output, regs.base, none]
    exact BitVec.add_zero _
  have copy : B[offset].toNat % 4 = 1 ∨ B[offset].toNat % 4 = 2 := by
    apply Classical.byContradiction
    intro notCopy
    by_cases literal : B[offset].toNat % 4 = 0 ∧ B[offset].toNat / 4 < 60
    · have := (tagFields_literal B[offset] (B.drop (offset + 1)) word literal.1 literal.2).2.1
      omega
    · have := other_tag B[offset].toNat word literal notCopy
      omega
  have parsed := tagFields_copy B[offset] (B.drop (offset + 1))
    (by simp only [List.length_drop]; omega) copy
  rw [wordName, one] at parsed
  have advance := advance_copy (B.drop offset) head declared
    (tagFields B[offset].toNat).length 1 _ (by rw [split]; exact parsed) (by omega)
    ⟨by decide, some_⟩
  rw [copyBack_one _ _ some_] at advance
  refine load_byte_step (head.length - 1) rfl (swap hm)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; exact bound) ?_ ?_
  · change s.regs.r8.toBitVec + (-1#64) = _
    rw [← BitVec.sub_eq_add_neg, regs.output]
    exact address_sub q head.length 1 (by omega)
  rw [List.getElem_append_left (by omega)]
  generalize byteName : head[head.length - 1] = byte at *
  refine load_ones _ fun ones constant => ?_
  refine imul_step rfl rfl ?_
  intro f3
  refine Frame.CrcFold.movq_in_step rfl ?_
  refine Frame.CrcFold.punpckl_step rfl
    (v := BitVec.ofInt 128 (Int.ofBytes (List.replicate 16 byte))) ?_ ?_
  · rw [Frame.CrcFold.getX_setX_self]
    exact broadcast_vector byte ones constant
  refine eventually_trans _ _ _ _ (repeat_stores _ head tail byte q (Eq (B.At p) ⋆ R) (by omega)
    bound regs.output (Frame.CrcFold.getX_setX_self _ _ _) (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨rfl, m, state, memory⟩
  dsimp only at state
  have regs' : BodyRegisters t p q B.length head.length declared offset := by
    rw [state]; exact ⟨regs.cursor, regs.finish, regs.output, regs.base, regs.remaining⟩
  have saved : bodySaved t = bodySaved s := by
    rw [state]
    simp only [bodySaved, setX_scratch]
    rfl
  exact eventually_weaken _ _ _ _
    (fun st (post : bodySaved st.data = bodySaved t ∧ Taken B head tail p q R declared offset st) =>
      .inl ⟨post.1.trans saved, .inr post.2⟩)
    (advance_exec t B head (List.replicate 64 byte) tail p q R declared offset
      (1 + B[offset].toNat % 4) (tagFields B[offset].toNat).length 64 regs'.finish regs'.base
      regs'.output regs'.remaining (by rw [state]; exact fields.length)
      (by rw [state, Nat.add_comm 1]; exact fields.afterCopy) most (by simp) (by omega) outRoom
      (by rw [List.take_replicate, Nat.min_eq_left most]; exact advance)
      (by rw [state]; exact swap memory))

end
end SnappyAsm.X64.Block
