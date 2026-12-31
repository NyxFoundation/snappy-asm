import SnappyAsm.X64.Block.RepeatBits
import SnappyAsm.X64.Block.BackrefState

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def broadcastSaved (s : MachineData) : MachineData :=
  {s with
    regs := {s.regs with rax := 0, rcx := 0}
    status := .mk false false false false false false}

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem repeat_setup (s : MachineData) (head tail : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (valid : 0 < head.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      broadcastSaved st.data = broadcastSaved s ∧ st.pc = (exe).addrOf 269 ∧
      st.data.regs.rax.toBitVec = broadcastByte head[head.length - 1])
      ⟨s, (exe).addrOf 258⟩ := by
  refine label_step rfl ?_
  refine load_byte_step (head.length - 1) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) ?_ ?_
  · change s.regs.r8.toBitVec + (-1#64) = _
    rw [← BitVec.sub_eq_add_neg, output, address_sub q _ _ (by omega)]
  rw [List.getElem_append_left (by omega)]
  refine move_step rfl rfl ?_
  refine Frame.shl8_step rfl ?_
  intro f1
  refine or_step rfl ?_
  intro f2
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine move_step rfl rfl ?_
  refine Frame.shl16_step rfl ?_
  intro f3
  refine or_step rfl ?_
  intro f4
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine move_step rfl rfl ?_
  refine shl32_step rfl ?_
  intro f5
  refine or_step rfl ?_
  intro f6
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨rfl, rfl, rfl⟩

end
end SnappyAsm.X64.Block
