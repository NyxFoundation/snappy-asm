import SnappyAsm.X64.Block.LiteralReads

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- All four extended literal widths, including nonminimal encodings. -/
theorem literal_extended (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset width : Nat) (hw : 1 ≤ width ∧ width ≤ 4)
    (room : offset + width ≤ B.length) (bound : B.length ≤ 2 ^ 64)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (count : s.regs.r11.toBitVec = .ofNat 64 width)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (LiteralReadPost s B offset width) ⟨s, (exe).addrOf 72⟩ := by
  refine eventually_trans _ _ _ _ (literal_select s) ?_
  rintro st ⟨f, rfl⟩
  have cases : width = 1 ∨ width = 2 ∨ width = 3 ∨ width = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · have reg : s.regs.r11 = 1 := UInt64.toBitVec_inj.mp count
    have target : literalTarget s.regs.r11 = 81 := by rw [reg]; rfl
    rw [target]
    exact literal_read1 {s with status := f} B p R offset room bound cursor hm
  · have reg : s.regs.r11 = 2 := UInt64.toBitVec_inj.mp count
    have target : literalTarget s.regs.r11 = 85 := by rw [reg]; rfl
    rw [target]
    exact literal_read2 {s with status := f} B p R offset room bound cursor hm
  · have reg : s.regs.r11 = 3 := UInt64.toBitVec_inj.mp count
    have target : literalTarget s.regs.r11 = 89 := by rw [reg]; rfl
    rw [target]
    exact literal_read3 {s with status := f} B p R offset room bound cursor hm
  · have reg : s.regs.r11 = 4 := UInt64.toBitVec_inj.mp count
    have target : literalTarget s.regs.r11 = 78 := by rw [reg]; rfl
    rw [target]
    exact literal_read4 {s with status := f} B p R offset room bound cursor hm

end
end SnappyAsm.X64.Block
