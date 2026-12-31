import SnappyAsm.X64.Frame.CrcFold.Correctness
import SnappyAsm.X64.Frame.Concrete

/-! # A constructed call of each folding program

The input has 200 bytes, so the start, the join, the reduction, the copy of the tail and the table
program all run. The return address, the context, the input, an output that does not hold the
input yet, the table and eight bytes of the caller lie one after the other in memory. -/

namespace SnappyAsm.X64.Frame.CrcFold.Concrete

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (Layout WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

set_option maxRecDepth 8192

def input : List UInt8 := (List.range 200).map UInt8.ofNat
def output : List UInt8 := List.replicate 200 0xa5
def guard : List UInt8 := List.replicate 8 0x5a
def context (size target : BitVec 64) : List UInt8 := Frame.Concrete.context 272 size |> (setQword · 12 target)

/-- Every instruction takes one byte, and the table lands behind the buffers. -/
@[instance_reducible] def layoutAt (start : Int64) (P : Program) : Layout P :=
  ⟨start, fun _ => 1, fun _ => by decide, fun _ => 0⟩

theorem fits (code : Program) (start : Int64)
    (h : @Kraken.Program.size _ _ code (layoutAt start code) ≤ 1024) :
    @Kraken.Program.size _ _ (code ++ [.byteArray ⟨crcTableBytes.toArray⟩]) (layoutAt start _) <
      2 ^ 64 := by
  letI := layoutAt start (code ++ [.byteArray ⟨crcTableBytes.toArray⟩])
  rw [Kraken.Program.size_append, Frame.Concrete.data_size]
  simp only [ByteArray.size, List.size_toArray, crcTableBytes_length]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h _) (by decide)

theorem program_code (copy : Bool) :
    program copy = (foldProgram copy ++ Crc.loopCode) ++
      [.byteArray ⟨crcTableBytes.toArray⟩] := by
  rw [program, tablePart, Crc.tableProgram, List.append_assoc]

def startOf (copy : Bool) : Int64 := if copy then 398 else 235

instance programLayout (copy : Bool) : WellFormedLayout (program copy) where
  toLayout := layoutAt (startOf copy) (program copy)
  no_overflow := by
    rw [show Kraken.Program.size (program copy) (layout := layoutAt (startOf copy) (program copy)) =
      Kraken.Program.size ((foldProgram copy ++ Crc.loopCode) ++
        [.byteArray ⟨crcTableBytes.toArray⟩]) (layout := layoutAt (startOf copy) _) by
          rw [program_code]]
    exact fits _ _ (by cases copy <;> decide +kernel)
  unique_labels := by cases copy <;> decide +kernel

theorem checksum_table :
    ((Kraken.Program.toExecutable (program false)).addrOf 244).toBitVec = 472#64 := by rfl
theorem copy_table :
    ((Kraken.Program.toExecutable (program true)).addrOf 284).toBitVec = 672#64 := by rfl

def memory (C B O T : List UInt8) : List UInt8 :=
  Frame.Concrete.retBytes ++ (C ++ (B ++ (O ++ (T ++ guard))))

def state (C B O T : List UInt8) : MachineData :=
  { regs := { rsp := 8, rdi := 16 }, dmem := (memory C B O T).At 8#64 }

/-- The regions are owned one by one, whatever their contents. -/
theorem call_owned (C B O T : List UInt8) (hC : C.length = 256) (hB : B.length = 200)
    (hO : O.length ≤ 200) (hT : T.length = 16384) :
    SysV.Call 0 (Eq (C.At 16#64) ⋆ (Eq (B.At 272#64) ⋆ (Eq (O.At 472#64) ⋆
      (Eq (T.At (472#64 + .ofNat 64 O.length)) ⋆
        Eq (guard.At (472#64 + .ofNat 64 O.length + 16384#64)))))) 32768 (state C B O T) := by
  have hr : Frame.Concrete.retBytes.length = 8 := Int.toBytes_length 8 _
  have hg : guard.length = 8 := rfl
  have hm : Eq ((memory C B O T).At 8#64) (state C B O T).dmem := rfl
  unfold memory at hm
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append, hr, hC, hB, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hC, hB, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hB, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [hT, hg]; omega)] at hm
  simp only [hr, hC, hB, hT, show 8#64 + 8#64 = 16#64 from rfl,
    show 16#64 + 256#64 = 272#64 from rfl, show 272#64 + 200#64 = 472#64 from rfl] at hm
  have hsp : (state C B O T).regs.rsp.toBitVec = 8#64 := by
    change (8 : UInt64).toBitVec = 8#64
    decide
  refine ⟨?_, rfl, ?_⟩
  · change (8 : UInt64).toBitVec.toNat % 16 = 8
    decide
  · simpa only [Reserve, Owned.zero, emp_sep, Frame.Concrete.retBytes, hsp, RetCell] using hm

def checksumFrame : Mem 64 → Prop := Eq (guard.At 16856#64)
def copyFrame : Mem 64 → Prop := Eq (guard.At 17056#64)

theorem checksum_call :
    SysV.Call 0 (Eq ((context 200 0).At 16#64) ⋆ (Eq (input.At (qwordAt (context 200 0) 10)) ⋆
      (Eq (crcTableBytes.At ((Kraken.Program.toExecutable (program false)).addrOf 244).toBitVec) ⋆
        checksumFrame))) 32768 (state (context 200 0) input [] crcTableBytes) := by
  rw [checksum_table, show qwordAt (context 200 0) 10 = 272#64 by decide]
  have h := call_owned (context 200 0) input [] crcTableBytes (by decide) (by decide) (by decide)
    crcTableBytes_length
  have empty : Eq (([] : List UInt8).At 472#64) = (emp : Mem 64 → Prop) := by
    funext m
    exact propext ⟨fun h => h.symm, fun h => h.symm⟩
  rw [empty, emp_sep] at h
  exact h

theorem copy_call :
    SysV.Call 0 (Eq ((context 200 472).At 16#64) ⋆
      (Eq (input.At (qwordAt (context 200 472) 10)) ⋆
        (Eq (output.At (qwordAt (context 200 472) 12)) ⋆
          (Eq (crcTableBytes.At ((Kraken.Program.toExecutable (program true)).addrOf 284).toBitVec) ⋆
            copyFrame)))) 32768 (state (context 200 472) input output crcTableBytes) := by
  rw [copy_table, show qwordAt (context 200 472) 10 = 272#64 by decide,
    show qwordAt (context 200 472) 12 = 472#64 by decide]
  exact call_owned (context 200 472) input output crcTableBytes (by decide) (by decide) (by decide)
    crcTableBytes_length

theorem state_argument (C B O T : List UInt8) :
    (state C B O T).regs.rdi.toBitVec = 16#64 := by
  change (16 : UInt64).toBitVec = 16#64
  decide

end SnappyAsm.X64.Frame.CrcFold.Concrete
