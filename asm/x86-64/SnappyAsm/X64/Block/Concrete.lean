import SnappyAsm.X64.Block.Correctness
import SnappyAsm.X64.Block.Length.Correctness
import SnappyAsm.X64.Frame.Concrete

namespace SnappyAsm.X64.Block.Concrete

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
open Frame.Concrete (state frame call_owned state_argument unitLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

instance lengthLayout : WellFormedLayout Length.program where
  toLayout := unitLayout Length.program
  no_overflow := by decide
  unique_labels := by decide

instance blockLayout : WellFormedLayout program where
  toLayout := unitLayout program
  no_overflow := by decide
  unique_labels := by decide

def input : List UInt8 := [5, 0, 65, 1, 1]
def output : List UInt8 := List.replicate 8 238
def context : List UInt8 :=
  setQword (writeResults (List.replicate 256 0) 272 5 512) 13 8

def lengthFrame : Mem 64 → Prop := Eq (output.At 512#64) ⋆ frame input

theorem length_call :
    SysV.Call 0 (Eq (context.At 16#64) ⋆
      (Eq (input.At (qwordAt context 10)) ⋆ lengthFrame))
      32768 (state context input output) := by
  rw [show qwordAt context 10 = 272#64 by decide]
  exact call_owned _ _ _ (by decide) (by decide) (by decide)

theorem block_call :
    SysV.Call 0 (Eq (context.At 16#64) ⋆
      (Eq (input.At (qwordAt context 10)) ⋆
        (Eq (output.At (qwordAt context 12)) ⋆ frame input)))
      32768 (state context input output) := by
  rw [show qwordAt context 10 = 272#64 by decide,
    show qwordAt context 12 = 512#64 by decide]
  exact call_owned _ _ _ (by decide) (by decide) (by decide)

end SnappyAsm.X64.Block.Concrete
