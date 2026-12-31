import SnappyAsm.X64.Block.Arithmetic
import SnappyAsm.X64.Block.Header

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def tagTarget (byte : UInt8) : Nat :=
  if byte.toNat % 4 = 0 then 64 else if byte.toNat % 4 = 1 then 145
  else if byte.toNat % 4 = 2 then 157 else 166

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem dispatch_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = { s with status := f } ∧
      st.pc = (exe).addrOf (if s.regs.rsi = s.regs.rdx then 403 else 52))
      ⟨s, (exe).addrOf 49⟩ := by
  refine label_step rfl ?_
  refine cmp_step rfl rfl rfl ?_
  intro f hz hc
  refine jz_step 403 rfl rfl hz ?_ ?_
  · intro equal
    have equal' : s.regs.rsi = s.regs.rdx := UInt64.toBitVec_inj.mp equal
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left equal']⟩
  · intro different
    have different' : s.regs.rsi ≠ s.regs.rdx := fun h => different (congrArg UInt64.toBitVec h)
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right different']⟩

theorem tag_dispatch (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset < B.length)
    (bound : B.length ≤ 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      Length.varintSaved st.data = Length.varintSaved s ∧
      st.data.regs.rsi.toBitVec = p + .ofNat 64 (offset + 1) ∧
      st.data.regs.r11.toBitVec = .ofNat 64 (B[offset].toNat / 4) ∧
      st.pc = (exe).addrOf (tagTarget B[offset]))
      ⟨s, (exe).addrOf 52⟩ := by
  refine load_byte_step offset rfl hm room bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine inc_step rfl rfl ?_
  intro f1
  refine move_step rfl rfl ?_
  refine shr2_step rfl ?_
  intro f2
  refine and_const_step rfl ?_
  intro f3
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  simp only [show Int64.toBitVec 3 = 3#64 from rfl,
    (tag_fields B[offset]).1, (tag_fields B[offset]).2]
  have position : s.regs.rsi.toBitVec + 1#64 = p + .ofNat 64 (offset + 1) := by
    rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bounded : B[offset].toNat % 4 < 2 ^ 64 := by omega
  have equal (n : Nat) (hn : n < 2 ^ 64) :
      BitVec.ofNat 64 (B[offset].toNat % 4) = BitVec.ofNat 64 n ↔ B[offset].toNat % 4 = n := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded, Nat.mod_eq_of_lt hn]
  refine cmp_const_step rfl rfl rfl ?_
  intro f4 hz hc
  refine jz_step 64 rfl rfl hz ?_ ?_
  · intro zero
    have zero' := (equal 0 (by decide)).mp zero
    exact Eventually.done _ ⟨rfl, position, rfl, by simp [tagTarget, zero']⟩
  · intro notzero
    have notzero' : B[offset].toNat % 4 ≠ 0 := fun h => notzero ((equal 0 (by decide)).mpr h)
    refine cmp_const_step rfl rfl rfl ?_
    intro f5 hz hc
    refine jz_step 145 rfl rfl hz ?_ ?_
    · intro one
      have one' := (equal 1 (by decide)).mp one
      exact Eventually.done _ ⟨rfl, position, rfl,
        by simp [tagTarget, one']⟩
    · intro notone
      have notone' : B[offset].toNat % 4 ≠ 1 := fun h => notone ((equal 1 (by decide)).mpr h)
      refine cmp_const_step rfl rfl rfl ?_
      intro f6 hz hc
      refine jz_step 157 rfl rfl hz ?_ ?_
      · intro two
        have two' := (equal 2 (by decide)).mp two
        exact Eventually.done _ ⟨rfl, position, rfl,
          by simp [tagTarget, two']⟩
      · intro nottwo
        have nottwo' : B[offset].toNat % 4 ≠ 2 := fun h => nottwo ((equal 2 (by decide)).mpr h)
        refine jump_step 166 rfl rfl ?_
        exact Eventually.done _ ⟨rfl, position, rfl,
          by simp only [tagTarget, notzero', notone', nottwo', ↓reduceIte]⟩

end
end SnappyAsm.X64.Block
