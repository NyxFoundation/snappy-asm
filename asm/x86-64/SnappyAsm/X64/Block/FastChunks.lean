import SnappyAsm.X64.Block.FastSteps
import SnappyAsm.X64.Block.LiteralPair

/-! # Sixteen bytes at a time

Every fast path writes a run of bytes after the output so far, whatever they are: a literal, a
pattern copied from the output itself, or one repeated byte. The run may be longer than the tag;
the caller of these theorems cuts it. -/

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The sixteen bytes at `address` are owned and are `bytes`. -/
def Reads (m : Mem 64) (address : BitVec 64) (bytes : List UInt8) : Prop :=
  ∃ (X : List UInt8) (p : BitVec 64) (start : Nat) (R : Mem 64 → Prop),
    (m =⋆ Eq (X.At p) ⋆ R) ∧ start + 16 ≤ X.length ∧ X.length ≤ 2 ^ 64 ∧
    address = p + .ofNat 64 start ∧ (X.drop start).take 16 = bytes

/-- The output with the first `done` bytes of the run written. -/
def written (head data tail : List UInt8) (done : Nat) : List UInt8 :=
  head ++ data.take done ++ tail.drop done

theorem written_length (head data tail : List UInt8) (done : Nat) (sized : done ≤ data.length)
    (room : done ≤ tail.length) :
    (written head data tail done).length = head.length + tail.length := by
  simp only [written, List.length_append, List.length_take, List.length_drop]; omega

theorem written_next (head data tail : List UInt8) (done : Nat) (sized : done + 16 ≤ data.length)
    (room : done + 16 ≤ tail.length) :
    replaceSlice (written head data tail done) ((data.drop done).take 16) (head.length + done) =
      written head data tail (done + 16) := by
  have front : (head ++ data.take done).length = head.length + done := by
    simp only [List.length_append, List.length_take]; omega
  have chunk : ((data.drop done).take 16).length = 16 := by
    simp only [List.length_take, List.length_drop]; omega
  rw [written, ← front, replaceSlice_append _ _ _ (by rw [chunk, List.length_drop]; omega), chunk,
    List.drop_drop, List.append_assoc head, ← List.take_add, ← written]

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

theorem chunks_exec (count i first : Nat) (src : Reg64) (s : MachineData)
    (head data tail : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop)
    (code : ∀ j, j < count → P[i + 2 * j]? = some (vectorLoad src (.ofNat (16 * (first + j)))) ∧
      P[i + 2 * j + 1]? = some (vectorStore .r8 (.ofNat (16 * (first + j)))))
    (sized : 16 * (first + count) ≤ data.length) (room : 16 * (first + count) ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (reads : ∀ k, first ≤ k → k < first + count → ∀ m,
      (m =⋆ Eq ((written head data tail (16 * k)).At q) ⋆ R) →
      Reads m (s.regs.get64 src + .ofNat 64 (16 * k)) ((data.drop (16 * k)).take 16))
    (hm : s.dmem =⋆ Eq ((written head data tail (16 * first)).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      wordSaved st.data = wordSaved s ∧ st.data.regs = s.regs ∧
      st.pc = (exe).addrOf (i + 2 * count) ∧
      (st.data.dmem =⋆ Eq ((written head data tail (16 * (first + count))).At q) ⋆ R))
      ⟨s, (exe).addrOf i⟩ := by
  induction count generalizing i first s with
  | zero => exact Eventually.done _ ⟨rfl, rfl, rfl, hm⟩
  | succ count ih =>
    obtain ⟨X, p, start, R', source, fits, small, address, bytes⟩ :=
      reads first (Nat.le_refl _) (by omega) s.dmem hm
    have length := written_length head data tail (16 * first) (by omega) (by omega)
    have here := code 0 (by omega)
    refine load_vector_step start here.1 source fits small address ?_
    rw [bytes]
    refine store_vector_step (head.length + 16 * first) ((data.drop (16 * first)).take 16) here.2 hm
      (by omega) (by omega) (by simp only [List.length_take, List.length_drop]; omega)
      ?_ (loaded_vector _ _) ?_
    · change s.regs.r8.toBitVec + .ofNat 64 (16 * first) = _
      rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]
    intro m stored
    rw [written_next head data tail _ (by omega) (by omega)] at stored
    refine eventually_weaken _ _ _ _ ?_ (ih (i + 2) (first + 1) _ ?_ (by omega) (by omega) ?_ ?_ stored)
    · rintro st ⟨saved, regs, pc, memory⟩
      refine ⟨saved, regs, ?_, ?_⟩
      · rw [pc]; congr 1; omega
      · rw [show first + (count + 1) = first + 1 + count by omega]; exact memory
    · intro j small
      have next := code (j + 1) (by omega)
      rw [show i + 2 * (j + 1) = i + 2 + 2 * j by omega,
        show first + (j + 1) = first + 1 + j by omega] at next
      exact next
    · exact output
    · intro k low high m hm
      exact reads k (by omega) (by omega) m hm

end
end SnappyAsm.X64.Block
