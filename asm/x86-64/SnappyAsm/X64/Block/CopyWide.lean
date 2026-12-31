import SnappyAsm.X64.Block.CopyParsing

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def copyWideState (s : MachineData) (f : StatusFlags) : MachineData :=
  {s with regs := {s.regs with rax := ⟨s.regs.rdx.toBitVec - s.regs.rsi.toBitVec⟩}, status := f}

theorem copy_wide_guard (width : Nat) (valid : width = 2 ∨ width = 4) (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = copyWideState s f ∧ st.pc = (exe).addrOf
        (if (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < width then 291
         else if width = 2 then 162 else 171))
      ⟨s, (exe).addrOf (if width = 2 then 157 else 166)⟩ := by
  rcases valid with rfl | rfl
  · exact copy2_guard s
  · exact copy4_guard s

theorem copy_wide_read (width : Nat) (valid : width = 2 ∨ width = 4)
    (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (offset : Nat) (room : offset + width ≤ B.length) (bound : B.length ≤ 2 ^ 64)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (CopyFieldsPost s B offset width)
      ⟨s, (exe).addrOf (if width = 2 then 162 else 171)⟩ := by
  rcases valid with rfl | rfl
  · exact copy_read2 s B p R offset room bound cursor hm
  · exact copy_read4 s B p R offset room bound cursor hm

theorem copy_parse_wide (kind : Nat) (notone : kind ≠ 1)
    (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (offset upper : Nat) (room : offset ≤ B.length) (bound : B.length < 2 ^ 64)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length)
    (tag : s.regs.r11.toBitVec = .ofNat 64 upper) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (CopyParsedPost s kind upper (B.drop offset))
      ⟨s, (exe).addrOf (if kind = 2 then 157 else 166)⟩ := by
  let width := if kind = 2 then 2 else 4
  have valid : width = 2 ∨ width = 4 := by unfold width; split <;> simp
  have start : (if width = 2 then 157 else 166) = (if kind = 2 then 157 else 166) := by
    unfold width; split <;> simp
  have gap : (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat = B.length - offset := by
    rw [finish, cursor, address_gap p _ _ room, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [← start]
  refine eventually_trans _ _ _ _ (copy_wide_guard width valid s) ?_
  rintro ⟨t, pc⟩ ⟨f, state, target⟩
  cases state
  rw [gap] at target
  by_cases enough : width ≤ B.length - offset
  · rw [ite_eq_right (by omega)] at target
    dsimp only at target
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (copy_wide_read width valid (copyWideState s f) B p R offset (by omega)
        (by omega) cursor hm)
    rintro st ⟨saved, pc, position, length, distance⟩
    refine ⟨saved, ?_⟩
    dsimp only [width] at enough
    simp only [copyTagFields, notone, ↓reduceIte, List.length_drop, enough, Nat.add_zero]
    exact ⟨pc, by simpa only [copyWideState, tag, ← BitVec.ofNat_add] using length,
      distance, position⟩
  · rw [ite_eq_left (by omega)] at target
    refine Eventually.done _ ⟨rfl, ?_⟩
    dsimp only [width] at enough
    simpa only [copyTagFields, notone, ↓reduceIte, List.length_drop, enough] using target

end
end SnappyAsm.X64.Block
