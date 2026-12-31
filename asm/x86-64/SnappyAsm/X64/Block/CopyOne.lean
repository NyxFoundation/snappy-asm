import SnappyAsm.X64.Block.CopyFields

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem copy_one_bits (upper : Nat) (bound : upper ≤ 63) :
    (BitVec.ofNat 64 upper >>> 3 = .ofNat 64 (upper / 8)) ∧
    (BitVec.ofNat 64 upper &&& 7#64 = .ofNat 64 (upper % 8)) := by
  have checked : ∀ n : Fin 64,
      (BitVec.ofNat 64 n.val >>> 3 = .ofNat 64 (n.val / 8)) ∧
      (BitVec.ofNat 64 n.val &&& 7#64 = .ofNat 64 (n.val % 8)) := by decide
  exact checked ⟨upper, by omega⟩

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem copy_read1 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset upper : Nat) (hu : upper ≤ 63)
    (room : offset < B.length) (bound : B.length ≤ 2 ^ 64)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (tag : s.regs.r11.toBitVec = .ofNat 64 upper) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      Length.varintSaved st.data = Length.varintSaved s ∧ st.pc = (exe).addrOf 174 ∧
      st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 1#64 ∧
      st.data.regs.r11.toBitVec = .ofNat 64 (upper % 8 + 4) ∧
      st.data.regs.rcx.toBitVec = .ofNat 64 (upper / 8 * 256 + B[offset].toNat))
      ⟨s, (exe).addrOf 148⟩ := by
  refine move_step rfl rfl ?_
  refine shr3_step rfl ?_
  intro f1
  refine Frame.shl8_step rfl ?_
  intro f2
  refine and_const_step rfl ?_
  intro f3
  refine add_const_step rfl rfl ?_
  intro f4
  refine load_byte_step offset rfl hm room bound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using cursor) ?_
  refine or_step rfl ?_
  intro f5
  refine inc_step rfl rfl ?_
  intro f6
  refine jump_step 174 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_, ?_⟩
  · change (s.regs.r11.toBitVec &&& 7#64) + 4#64 = _
    rw [tag, (copy_one_bits upper hu).2, ← BitVec.ofNat_add]
  · change ((s.regs.r11.toBitVec >>> 3) <<< 8) ||| .ofNat 64 B[offset].toNat = _
    rw [tag, (copy_one_bits upper hu).1, BitVec.or_comm,
      Length.append_digit _ _ 8 B[offset].toNat_lt, Nat.add_comm]

end
end SnappyAsm.X64.Block
