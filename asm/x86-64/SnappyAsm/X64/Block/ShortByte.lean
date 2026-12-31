import SnappyAsm.X64.Block.BackrefWords

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def shortByteCode : Program :=
  [ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rax 0))), storeByte,
   ins (.inc (.reg .r8))]

private theorem short_code (index : Fin 8) (j : Fin 5) :
    program[192 + 5 * index.val + j.val]? = shortByteCode[j.val]? := by
  have checked : ∀ i : Fin 8, ∀ k : Fin 5,
      program[192 + 5 * i.val + k.val]? = shortByteCode[k.val]? := by decide
  exact checked index j

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- One of eight unrolled sequential copies seeds a wider periodic suffix. -/
theorem short_byte (index : Fin 8) (s : MachineData) (head tail : List UInt8) (old : UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length)
    (bound : head.length + tail.length + 1 ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq ((head ++ old :: tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      backSaved st.data = backSaved s ∧ st.pc = (exe).addrOf (192 + 5 * index.val + 5) ∧
      (st.data.dmem =⋆ Eq ((head ++ head[head.length - offset] :: tail).At q) ⋆ R) ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 1#64 ∧
      st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rcx = s.regs.rcx)
      ⟨s, (exe).addrOf (192 + 5 * index.val)⟩ := by
  refine move_step (short_code index 0) rfl ?_
  refine sub_step (short_code index 1) rfl ?_
  intro f1
  refine load_byte_step (head.length - offset) (short_code index 2) hm
    (by simp only [List.length_append, List.length_cons]; omega)
    (by simp only [List.length_append, List.length_cons]; omega) ?_ ?_
  · change s.regs.r8.toBitVec - s.regs.rcx.toBitVec + 0#64 = _
    rw [BitVec.add_zero, output, distance, address_sub q _ _ valid.2]
  rw [List.getElem_append_left (by omega)]
  refine store_byte_step head.length head[head.length - offset] (short_code index 3) hm (by simp)
    (by simp only [List.length_append, List.length_cons]; omega)
    (by simpa only [Reg64s.set64, Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output)
    (loaded_low_byte _ _) ?_
  intro m stored
  rw [replaceSlice_append head (old :: tail) _ (by simp)] at stored
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.append_assoc, List.singleton_append] at stored
  refine inc_step (short_code index 4) rfl ?_
  intro f2
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨rfl, rfl, stored, rfl, rfl, rfl⟩

end
end SnappyAsm.X64.Block
