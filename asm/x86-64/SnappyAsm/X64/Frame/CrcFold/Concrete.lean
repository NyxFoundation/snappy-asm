import SnappyAsm.X64.Frame.CrcFold.Correctness
import SnappyAsm.X64.Frame.Concrete

/-! # A constructed call of each folding program

The input has 205 bytes, so the eight lanes, the join, one lane alone, the reduction, the quadword
and the last piece all run. The return address, the context, the input, an output that does not hold
the input yet and eight bytes of the caller lie one after the other in memory. There is no table. -/

namespace SnappyAsm.X64.Frame.CrcFold.Concrete

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (Layout WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

set_option maxRecDepth 8192

def input : List UInt8 := (List.range 205).map UInt8.ofNat
def output : List UInt8 := List.replicate 205 0xa5
def guard : List UInt8 := List.replicate 8 0x5a
def context (size target : BitVec 64) : List UInt8 := Frame.Concrete.context 272 size |> (setQword · 12 target)

/-- Every instruction takes one byte. -/
@[instance_reducible] def layoutAt (start : Int64) (P : Program) : Layout P :=
  ⟨start, fun _ => 1, fun _ => by decide, fun _ => 0⟩

instance programLayout (copy : Bool) : WellFormedLayout (program copy) where
  toLayout := layoutAt 1024 (program copy)
  no_overflow := by cases copy <;> decide +kernel
  unique_labels := by cases copy <;> decide +kernel

def memory (C B O : List UInt8) : List UInt8 := Frame.Concrete.retBytes ++ (C ++ (B ++ (O ++ guard)))

def state (C B O : List UInt8) : MachineData :=
  { regs := { rsp := 8, rdi := 16 }, dmem := (memory C B O).At 8#64 }

/-- The regions are owned one by one, whatever their contents. -/
theorem call_owned (C B O : List UInt8) (hC : C.length = 256) (hB : B.length = 205)
    (hO : O.length ≤ 205) :
    SysV.Call 0 (Eq (C.At 16#64) ⋆ (Eq (B.At 272#64) ⋆ (Eq (O.At 477#64) ⋆
      Eq (guard.At (477#64 + .ofNat 64 O.length))))) 32768 (state C B O) := by
  have hr : Frame.Concrete.retBytes.length = 8 := Int.toBytes_length 8 _
  have hg : guard.length = 8 := rfl
  have hm : Eq ((memory C B O).At 8#64) (state C B O).dmem := rfl
  unfold memory at hm
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append, hr, hC, hB, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hC, hB, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hB, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [hg]; omega)] at hm
  simp only [hr, hC, hB, show 8#64 + 8#64 = 16#64 from rfl,
    show 16#64 + 256#64 = 272#64 from rfl, show 272#64 + 205#64 = 477#64 from rfl] at hm
  have hsp : (state C B O).regs.rsp.toBitVec = 8#64 := by
    change (8 : UInt64).toBitVec = 8#64
    decide
  refine ⟨?_, rfl, ?_⟩
  · change (8 : UInt64).toBitVec.toNat % 16 = 8
    decide
  · simpa only [Reserve, Owned.zero, emp_sep, Frame.Concrete.retBytes, hsp, RetCell] using hm

def checksumFrame : Mem 64 → Prop := Eq (guard.At 477#64)
def copyFrame : Mem 64 → Prop := Eq (guard.At 682#64)

theorem checksum_call :
    SysV.Call 0 (Eq ((context 205 0).At 16#64) ⋆
      (Eq (input.At (qwordAt (context 205 0) 10)) ⋆ checksumFrame)) 32768
      (state (context 205 0) input []) := by
  rw [show qwordAt (context 205 0) 10 = 272#64 by decide]
  have h := call_owned (context 205 0) input [] (by decide) (by decide) (by decide)
  have empty : Eq (([] : List UInt8).At 477#64) = (emp : Mem 64 → Prop) := by
    funext m
    exact propext ⟨fun h => h.symm, fun h => h.symm⟩
  rw [empty, emp_sep] at h
  exact h

theorem copy_call :
    SysV.Call 0 (Eq ((context 205 477).At 16#64) ⋆
      (Eq (input.At (qwordAt (context 205 477) 10)) ⋆
        (Eq (output.At (qwordAt (context 205 477) 12)) ⋆ copyFrame))) 32768
      (state (context 205 477) input output) := by
  rw [show qwordAt (context 205 477) 10 = 272#64 by decide,
    show qwordAt (context 205 477) 12 = 477#64 by decide]
  exact call_owned (context 205 477) input output (by decide) (by decide) (by decide)

theorem state_argument (C B O : List UInt8) :
    (state C B O).regs.rdi.toBitVec = 16#64 := by
  change (16 : UInt64).toBitVec = 16#64
  decide

end SnappyAsm.X64.Frame.CrcFold.Concrete
