import SnappyAsm.X64.Block.CopyWide

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def TagParsedPost (s : MachineData) (input : List UInt8) (st : MachineState) : Prop :=
  Length.varintSaved st.data = Length.varintSaved s ∧
  match readTag input with
  | none => st.pc = (exe).addrOf 410
  | some tag => st.pc = (exe).addrOf (if tag.literal then 95 else 174) ∧
    st.data.regs.r11.toBitVec = .ofNat 64 (if tag.literal then tag.length - 1 else tag.length) ∧
    (tag.literal = false → st.data.regs.rcx.toBitVec = .ofNat 64 tag.offset) ∧
    st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + .ofNat 64 tag.consumed

theorem literal_post (s t : MachineData) (byte : UInt8) (rest : List UInt8)
    (st : MachineState) (kind : byte.toNat % 4 = 0)
    (saved : Length.varintSaved t = Length.varintSaved s)
    (cursor : t.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 1#64)
    (post : LiteralFieldsPost t (byte.toNat / 4) rest st) :
    TagParsedPost s (byte :: rest) st := by
  rcases post with ⟨keep, post⟩
  refine ⟨keep.trans saved, ?_⟩
  rw [readTag_literal byte rest kind]
  cases fields : literalFields (byte.toNat / 4) rest with
  | none => simpa only [fields, Option.map_none] using post
  | some pair =>
    rcases pair with ⟨value, count⟩
    simp only [fields, Option.map_some, Bool.true_eq, ↓reduceIte, Nat.add_sub_cancel] at post ⊢
    rcases post with ⟨pc, length, position⟩
    refine ⟨pc, length, by simp, ?_⟩
    rw [position, cursor, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 count]

theorem copy_post (s t : MachineData) (byte : UInt8) (rest : List UInt8)
    (st : MachineState) (kind : byte.toNat % 4 ≠ 0)
    (saved : Length.varintSaved t = Length.varintSaved s)
    (cursor : t.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 1#64)
    (post : CopyParsedPost t (byte.toNat % 4) (byte.toNat / 4) rest st) :
    TagParsedPost s (byte :: rest) st := by
  rcases post with ⟨keep, post⟩
  refine ⟨keep.trans saved, ?_⟩
  rw [readTag_copy byte rest kind]
  cases fields : copyTagFields (byte.toNat % 4) (byte.toNat / 4) rest with
  | none => simpa only [fields, Option.map_none] using post
  | some triple =>
    rcases triple with ⟨length, offset, count⟩
    simp only [fields, Option.map_some, Bool.false_eq_true, ↓reduceIte] at post ⊢
    rcases post with ⟨pc, size, distance, position⟩
    refine ⟨pc, size, fun _ => distance, ?_⟩
    rw [position, cursor, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 count]

end
end SnappyAsm.X64.Block
