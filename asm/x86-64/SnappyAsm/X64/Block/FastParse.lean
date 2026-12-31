import SnappyAsm.X64.Block.FastSteps
import SnappyAsm.X64.Block.BodyState
import SnappyAsm.X64.Frame.Crc.Rip
import SnappyAsm.Spec.Block.TagFacts

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- What the fast path keeps until it has decided to take a tag. -/
def fastSaved (s : MachineData) : MachineData :=
  {s with
    regs := {s.regs with
      rax := 0, rbx := 0, rcx := 0, r11 := 0, r12 := 0, r13 := 0, r14 := 0, r15 := 0}
    status := .mk false false false false false false}

theorem bodySaved_of_fast {s t : MachineData}
    (saved : fastSaved t = fastSaved s) : bodySaved t = bodySaved s := by
  have h := congrArg bodySaved saved
  exact h

theorem BodyRegisters.after_fast {s t : MachineData} {p q : BitVec 64}
    {inputSize outputSize declared offset : Nat}
    (h : BodyRegisters s p q inputSize outputSize declared offset)
    (saved : fastSaved t = fastSaved s) :
    BodyRegisters t p q inputSize outputSize declared offset :=
  ⟨(congrArg (fun v => v.regs.rsi.toBitVec) saved).trans h.cursor,
    (congrArg (fun v => v.regs.rdx.toBitVec) saved).trans h.finish,
    (congrArg (fun v => v.regs.r8.toBitVec) saved).trans h.output,
    (congrArg (fun v => v.regs.r9.toBitVec) saved).trans h.base,
    (congrArg (fun v => v.regs.r10.toBitVec) saved).trans h.remaining⟩

/-- The registers after the tag byte `tag` at `offset` and the four bytes `word` after it. -/
structure FastFields (s : MachineData) (p : BitVec 64) (offset tag word : Nat) : Prop where
  distance : s.regs.rcx.toBitVec = .ofNat 64 (fastOffset tag word)
  length : s.regs.r11.toBitVec = .ofNat 64 (tagFields tag).length
  kind : s.regs.rbx.toBitVec = .ofNat 64 (tag % 4)
  afterLiteral : s.regs.r12.toBitVec = p + .ofNat 64 (offset + (tag / 4 + 2))
  afterCopy : s.regs.r13.toBitVec = p + .ofNat 64 (offset + (tag % 4 + 1))
  payload : s.regs.r14.toBitVec = p + .ofNat 64 (offset + 1)

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ParsePost (s : MachineData) (B : List UInt8) (p : BitVec 64) (left offset : Nat)
    (st : MachineState) : Prop :=
  fastSaved st.data = fastSaved s ∧
  (st.pc = (exe).addrOf 49 ∨
    st.pc = (exe).addrOf 442 ∧ 80 ≤ left ∧ ∃ room : offset + 80 ≤ B.length,
      FastFields st.data p offset B[offset].toNat (littleEndian ((B.drop (offset + 1)).take 4)))

theorem fast_parse (s : MachineData) (B : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (produced declared offset : Nat) (inRoom : offset ≤ B.length) (inBound : B.length < 2 ^ 64)
    (declaredBound : declared < 2 ^ 32)
    (regs : BodyRegisters s p q B.length produced declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (tagTableBytes.At ((exe).addrOf 535).toBitVec) ⋆ R)) :
    Eventually (step1 exe) (ParsePost s B p (declared - produced) offset)
      ⟨s, (exe).addrOf 417⟩ := by
  have gap : s.regs.rdx.toBitVec - s.regs.rsi.toBitVec = .ofNat 64 (B.length - offset) := by
    rw [regs.finish, regs.cursor, address_gap p _ _ inRoom]
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine sub_step rfl gap ?_
  intro f1
  refine cmp_const_step rfl rfl rfl ?_
  intro f2 _ hc
  refine jb_step 49 rfl rfl hc ?_ ?_
  · intro _; exact Eventually.done _ ⟨rfl, .inl rfl⟩
  intro enough
  have room : offset + 80 ≤ B.length := by
    change ¬ (BitVec.ofNat 64 (B.length - offset)).toNat < 80 at enough
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at enough
    omega
  refine cmp_const_step rfl regs.remaining rfl ?_
  intro f3 _ hc
  refine jb_step 49 rfl rfl hc ?_ ?_
  · intro _; exact Eventually.done _ ⟨rfl, .inl rfl⟩
  intro space
  have left : 80 ≤ declared - produced := by
    change ¬ (BitVec.ofNat 64 (declared - produced)).toNat < 80 at space
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at space
    omega
  have small := B[offset].toNat_lt
  have fields := tagEntry_fields B[offset].toNat small
  have table := swap hm
  have slice : ((B.drop (offset + 1)).take 4).length = 4 := slice_length B _ 4 (by omega)
  refine load_byte_step offset rfl hm (by omega) (by omega)
    (by change s.regs.rsi.toBitVec + 0#64 = _; rw [BitVec.add_zero]; exact regs.cursor) ?_
  refine Frame.Crc.lea_rip_step 535 rfl rfl ?_
  refine load_index_step B[offset].toNat rfl
    (X := tagTableBytes) (p := ((exe).addrOf 535).toBitVec) (R := Eq (B.At p) ⋆ R)
    (by rw [sep_comm_l]; exact hm)
    (by rw [tagTableBytes_length]; omega) (by rw [tagTableBytes_length]; decide) ?_ ?_
  · change ((exe).addrOf 535).toBitVec + BitVec.ofNat 64 B[offset].toNat * 8#64 + 0#64 = _
    rw [BitVec.add_zero, ← BitVec.ofNat_mul, Nat.mul_comm]
  rw [show qwordAt tagTableBytes B[offset].toNat = tagEntry B[offset].toNat from
    tagTableBytes_entry _ small]
  refine load_dword_step (offset + 1) rfl hm (by omega) (by omega)
    (by change s.regs.rsi.toBitVec + 1#64 = _
        rw [regs.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
  rw [dword_value _ slice]
  refine move_step rfl rfl ?_
  refine and_const_step rfl ?_
  intro f4
  refine shr2_step rfl ?_
  intro f5
  refine lea_sum_step rfl rfl ?_
  refine lea_sum_step rfl rfl ?_
  refine lea_step rfl rfl ?_
  refine move_step rfl rfl ?_
  refine Frame.CrcFold.shr32_step rfl ?_
  intro f6
  refine Frame.and_step rfl ?_
  intro f7
  refine move_step rfl rfl ?_
  refine and_const_step rfl ?_
  intro f8
  refine add_step rfl rfl ?_
  intro f9
  refine shr16_step rfl ?_
  intro f10
  refine and_const_step rfl ?_
  intro f11
  refine Eventually.done _ ⟨rfl, .inr ⟨rfl, left, room, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change (BitVec.ofNat 64 _ &&& tagEntry B[offset].toNat >>> 32) +
      (tagEntry B[offset].toNat &&& 65535#64) = _
    rw [fields.1, fields.2.1, masked_word, ← BitVec.ofNat_add, Nat.add_comm]
    rfl
  · exact fields.2.2
  · exact (tag_fields B[offset]).2
  · change s.regs.rsi.toBitVec + BitVec.ofNat 64 B[offset].toNat >>> 2 + 2#64 = _
    rw [(tag_fields B[offset]).1, regs.cursor]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  · change s.regs.rsi.toBitVec + (BitVec.ofNat 64 B[offset].toNat &&& 3#64) + 1#64 = _
    rw [(tag_fields B[offset]).2, regs.cursor]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  · change s.regs.rsi.toBitVec + 1#64 = _
    rw [regs.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]

end
end SnappyAsm.X64.Block
