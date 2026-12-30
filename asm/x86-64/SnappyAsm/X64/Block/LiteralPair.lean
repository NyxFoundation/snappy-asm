import SnappyAsm.X64.Block.LiteralWords

namespace SnappyAsm.X64.Block
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def wordSaved (s : MachineData) : MachineData :=
  {s with regs := {s.regs with rax := 0}, dmem := ∅}

private theorem pair_code (index : Fin 8) :
    program[107 + 2 * index.val]? = some
      (ins (.mov (.reg .rax) (.mem (at_ .rsi (.ofNat (8 * index.val)))))) ∧
    program[107 + 2 * index.val + 1]? = some
      (ins (.mov (.mem (at_ .r8 (.ofNat (8 * index.val)))) (.reg .rax))) := by
  have checked : ∀ i : Fin 8,
      program[107 + 2 * i.val]? = some
        (ins (.mov (.reg .rax) (.mem (at_ .rsi (.ofNat (8 * i.val)))))) ∧
      program[107 + 2 * i.val + 1]? = some
        (ins (.mov (.mem (at_ .r8 (.ofNat (8 * i.val)))) (.reg .rax))) := by decide
  exact checked index

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- One pair in the eight-word unrolled path has an exact byte-level frame. -/
theorem literal_pair (index : Fin 8) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (room : offset + 8 ≤ B.length) (outRoom : 8 ≤ tail.length)
    (inBound : B.length ≤ 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec + .ofNat 64 (8 * index.val) = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec + .ofNat 64 (8 * index.val) = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      wordSaved st.data = wordSaved s ∧ st.pc = (exe).addrOf (107 + 2 * index.val + 2) ∧
      (st.data.dmem =⋆ Eq (B.At p) ⋆
        (Eq ((head ++ (B.drop offset).take 8 ++ tail.drop 8).At q) ⋆ R)))
      ⟨s, (exe).addrOf (107 + 2 * index.val)⟩ := by
  refine load_word_step offset (pair_code index).1 hm room inBound input ?_
  refine store_word_step head.length ((B.drop offset).take 8) (pair_code index).2 (swap hm)
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using outBound) (slice_length B offset 8 room)
    output rfl ?_
  intro m stored
  rw [replaceSlice_append head tail _ (by rw [slice_length B offset 8 room]; exact outRoom),
    slice_length B offset 8 room] at stored
  exact Eventually.done _ ⟨rfl, rfl, swap stored⟩

end
end SnappyAsm.X64.Block
