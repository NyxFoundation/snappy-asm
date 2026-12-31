import SnappyAsm.X64.Block.Correctness
import SnappyAsm.X64.Block.Length.Correctness
import SnappyAsm.X64.Frame.CrcFold.Concrete

/-! # Constructed calls of the two block programs

The decoder's block has four literals and 200 bytes, so its middle tags take the fast path. The
output has eight more bytes than that. The return address, the context, the input, the output, the
table and eight bytes of the caller lie one after the other in memory. -/

namespace SnappyAsm.X64.Block.Concrete

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec.Block Std.ExtHashMap
open Frame.Concrete (state frame call_owned state_argument unitLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

instance lengthLayout : WellFormedLayout Length.program where
  toLayout := unitLayout Length.program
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

/-! ## The decoder -/

def run (count : Nat) : List UInt8 := .ofNat (4 * (count - 1)) :: (List.range count).map UInt8.ofNat
def block : List UInt8 := [200, 1] ++ run 60 ++ run 60 ++ run 60 ++ run 20
def blockOutput : List UInt8 := List.replicate 208 0xa5
def guard : List UInt8 := List.replicate 8 0x5a
def blockContext : List UInt8 :=
  setQword (writeResults (List.replicate 256 0) 272 206 478) 13 208

theorem table_fits (code : Program) (start : Int64)
    (h : @Kraken.Program.size _ _ code (Frame.CrcFold.Concrete.layoutAt start code) ≤ 1024) :
    @Kraken.Program.size _ _ (code ++ [.byteArray ⟨tagTableBytes.toArray⟩])
      (Frame.CrcFold.Concrete.layoutAt start _) < 2 ^ 64 := by
  letI := Frame.CrcFold.Concrete.layoutAt start (code ++ [.byteArray ⟨tagTableBytes.toArray⟩])
  rw [Kraken.Program.size_append, Frame.Concrete.data_size]
  simp only [ByteArray.size, List.size_toArray, tagTableBytes_length]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h _) (by decide)

instance blockLayout : WellFormedLayout program where
  toLayout := Frame.CrcFold.Concrete.layoutAt 199 program
  no_overflow := table_fits code 199 (by decide +kernel)
  unique_labels := by decide +kernel

theorem tag_table :
    ((Kraken.Program.toExecutable program).addrOf 535).toBitVec = 686#64 := by
  decide +kernel

def memory (C B O T : List UInt8) : List UInt8 :=
  Frame.Concrete.retBytes ++ (C ++ (B ++ (O ++ (T ++ guard))))

def blockState (C B O T : List UInt8) : MachineData :=
  { regs := { rsp := 8, rdi := 16 }, dmem := (memory C B O T).At 8#64 }

def blockFrame : Mem 64 → Prop := Eq (guard.At 2734#64)

/-- The regions are owned one by one, whatever their contents. -/
theorem block_owned (C B O T : List UInt8) (hC : C.length = 256) (hB : B.length = 206)
    (hO : O.length = 208) (hT : T.length = 2048) :
    SysV.Call 0 (Eq (C.At 16#64) ⋆ (Eq (B.At 272#64) ⋆ (Eq (O.At 478#64) ⋆
      (Eq (T.At 686#64) ⋆ blockFrame)))) 32768 (blockState C B O T) := by
  have hr : Frame.Concrete.retBytes.length = 8 := Int.toBytes_length 8 _
  have hg : guard.length = 8 := rfl
  have hm : Eq ((memory C B O T).At 8#64) (blockState C B O T).dmem := rfl
  unfold memory at hm
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append, hr, hC, hB, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hC, hB, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hB, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [hT, hg]; omega)] at hm
  simp only [hr, hC, hB, hO, hT, show 8#64 + 8#64 = 16#64 from rfl,
    show 16#64 + 256#64 = 272#64 from rfl, show 272#64 + 206#64 = 478#64 from rfl,
    show 478#64 + 208#64 = 686#64 from rfl, show 686#64 + 2048#64 = 2734#64 from rfl] at hm
  have hsp : (blockState C B O T).regs.rsp.toBitVec = 8#64 := by
    change (8 : UInt64).toBitVec = 8#64
    decide
  refine ⟨?_, rfl, ?_⟩
  · change (8 : UInt64).toBitVec.toNat % 16 = 8
    decide
  · simpa only [Reserve, Owned.zero, emp_sep, Frame.Concrete.retBytes, hsp, RetCell,
      blockFrame] using hm

theorem block_call :
    SysV.Call 0 (Eq (blockContext.At 16#64) ⋆
      (Eq (block.At (qwordAt blockContext 10)) ⋆
        (Eq (blockOutput.At (qwordAt blockContext 12)) ⋆
          (Eq (tagTableBytes.At ((Kraken.Program.toExecutable program).addrOf 535).toBitVec) ⋆
            blockFrame)))) 32768 (blockState blockContext block blockOutput tagTableBytes) := by
  rw [tag_table, show qwordAt blockContext 10 = 272#64 by decide,
    show qwordAt blockContext 12 = 478#64 by decide]
  exact block_owned _ _ _ _ (by decide) (by decide) (by decide) tagTableBytes_length

theorem block_argument (C B O T : List UInt8) :
    (blockState C B O T).regs.rdi.toBitVec = 16#64 := by
  change (16 : UInt64).toBitVec = 16#64
  decide

/-- The constructed block is a valid one of 200 bytes. -/
theorem block_result : (decode block 208).status = .ok ∧ (decode block 208).output.length = 200 := by
  decide +kernel

end SnappyAsm.X64.Block.Concrete
