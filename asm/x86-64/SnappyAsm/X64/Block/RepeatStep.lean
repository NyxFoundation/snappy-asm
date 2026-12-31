import SnappyAsm.X64.Block.RepeatSetup

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def fillSaved (s : MachineData) : MachineData :=
  {s with
    regs := {s.regs with r8 := 0, r11 := 0}
    status := .mk false false false false false false
    dmem := ∅}

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem repeat_byte (s : MachineData) (head tail : List UInt8) (old byte : UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop)
    (bound : head.length + tail.length + 1 ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (value : s.regs.rax.toBitVec = broadcastByte byte)
    (hm : s.dmem =⋆ Eq ((head ++ old :: tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      fillSaved st.data = fillSaved s ∧ st.pc = (exe).addrOf 276 ∧
      (st.data.dmem =⋆ Eq ((head ++ byte :: tail).At q) ⋆ R) ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 1#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 1#64)
      ⟨s, (exe).addrOf 279⟩ := by
  refine store_byte_step head.length byte rfl hm (by simp)
    (by simp only [List.length_append, List.length_cons]; omega)
    (by simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output) ?_ ?_
  · change (s.regs.rax.toBitVec.extractLsb' 0 64).extractLsb' 0 8 = byte.toBitVec
    rw [BitVec.extractLsb'_eq_self, value]
    exact (broadcast_spec byte).2
  intro m stored
  rw [replaceSlice_append head (old :: tail) _ (by simp)] at stored
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.append_assoc, List.singleton_append] at stored
  refine inc_step rfl rfl ?_
  intro f1
  refine dec_step rfl rfl ?_
  intro f2 hz
  refine jump_step 276 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, stored, rfl, rfl⟩

theorem repeat_word (s : MachineData) (head tail : List UInt8) (byte : UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (room : 8 ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (value : s.regs.rax.toBitVec = broadcastByte byte)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      fillSaved st.data = fillSaved s ∧ st.pc = (exe).addrOf 269 ∧
      (st.data.dmem =⋆ Eq ((head ++ List.replicate 8 byte ++ tail.drop 8).At q) ⋆ R) ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 8#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 8#64)
      ⟨s, (exe).addrOf 272⟩ := by
  refine store_word_step head.length (List.replicate 8 byte) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) (by simp)
    (by simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output)
    (value.trans (broadcast_spec byte).1) ?_
  intro m stored
  rw [replaceSlice_append head tail _ (by simpa using room), List.length_replicate] at stored
  refine add_const_step rfl rfl ?_
  intro f1
  refine sub_const_step rfl ?_
  intro f2
  refine jump_step 269 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, stored, rfl, rfl⟩

end
end SnappyAsm.X64.Block
