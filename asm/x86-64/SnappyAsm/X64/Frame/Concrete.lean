import SnappyAsm.X64.Frame.U24.Correctness
import SnappyAsm.X64.Frame.Crc.Correctness

namespace SnappyAsm.X64.Frame.Concrete

open Kraken.X64
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec Std.ExtHashMap

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

@[instance_reducible] def unitLayout (P : Program) : Layout P :=
  ⟨425, fun _ => 1, fun _ => by decide, fun _ => 0⟩

theorem data_size (b : ByteArray) [Layout ([.byteArray b] : Program)] :
    Kraken.Program.size ([.byteArray b] : Program) = b.size := by
  simp [Kraken.Program.size, Kraken.Layout.size]

instance crcLayout : WellFormedLayout Crc.program where
  toLayout := unitLayout Crc.program
  no_overflow := by
    rw [show Kraken.Program.size Crc.program (layout := unitLayout Crc.program) =
      Kraken.Program.size (Crc.code ++ [.byteArray ⟨crcTableBytes.toArray⟩])
        (layout := unitLayout _) by rw [Crc.program_code]]
    rw [Kraken.Program.size_append, data_size]
    have codeSize : @Kraken.Program.size _ _ Crc.code
        ((unitLayout (Crc.code ++ [.byteArray ⟨crcTableBytes.toArray⟩])).take Crc.code) = 87 := by
      rfl
    rw [codeSize]
    simp only [ByteArray.size, List.size_toArray, crcTableBytes_length]
    decide
  unique_labels := by decide

theorem crc_table_address :
    ((Kraken.Program.toExecutable Crc.program).addrOf 91).toBitVec = 512#64 := by
  rfl

def retBytes : List UInt8 := Int.toBytes 8 (32768 : Int64).toBitVec.toInt
def padding (B : List UInt8) : List UInt8 := List.replicate (240 - B.length) 0
def bytes (C B T : List UInt8) : List UInt8 := retBytes ++ (C ++ (B ++ (padding B ++ T)))
def state (C B T : List UInt8) : MachineData :=
  { regs := { rsp := 8, rdi := 16 }, dmem := (bytes C B T).At 8#64 }
def frame (B : List UInt8) : Mem 64 → Prop := Eq ((padding B).At (272#64 + .ofNat 64 B.length))

theorem call_owned (C B T : List UInt8) (hC : C.length = 256) (hB : B.length ≤ 240)
    (hT : T.length ≤ 16384) :
    SysV.Call 0 (Eq (C.At 16#64) ⋆ (Eq (B.At 272#64) ⋆ (Eq (T.At 512#64) ⋆ frame B)))
      32768 (state C B T) := by
  have hr : retBytes.length = 8 := Int.toBytes_length 8 _
  have hg : (padding B).length = 240 - B.length := List.length_replicate
  have hm : Eq ((bytes C B T).At 8#64) (state C B T).dmem := rfl
  unfold bytes at hm
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append, hr, hC, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hC, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hg]; omega),
    Mem.At_append_sep _ _ _ (by omega)] at hm
  simp only [hr, hC, hg, show 8#64 + 8#64 = 16#64 from rfl,
    show 16#64 + 256#64 = 272#64 from rfl] at hm
  have address : 272#64 + BitVec.ofNat 64 B.length + BitVec.ofNat 64 (240 - B.length) = 512#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hB]
    rfl
  rw [address, sep_comm (Eq ((padding B).At (272#64 + BitVec.ofNat 64 B.length)))] at hm
  have hsp : (state C B T).regs.rsp.toBitVec = 8#64 := by
    change (8 : UInt64).toBitVec = 8#64
    decide
  refine ⟨?_, rfl, ?_⟩
  · change (8 : UInt64).toBitVec.toNat % 16 = 8
    decide
  · simpa only [Reserve, Owned.zero, emp_sep, frame, retBytes, hsp, RetCell] using hm

def context (value count : BitVec 64) : List UInt8 :=
  writeResults (List.replicate 256 0) value count 0

def crcInput : List UInt8 := [97]
def crcContext : List UInt8 := context 272 1

theorem crc_call :
    SysV.Call 0 (Eq (crcContext.At 16#64) ⋆ (Eq (crcInput.At (qwordAt crcContext 10)) ⋆
      (Eq (crcTableBytes.At ((Kraken.Program.toExecutable Crc.program).addrOf 91).toBitVec) ⋆
        frame crcInput))) 32768 (state crcContext crcInput crcTableBytes) := by
  rw [crc_table_address, show qwordAt crcContext 10 = 272#64 by decide]
  exact call_owned _ _ _ (by decide) (by decide) (by rw [crcTableBytes_length]; decide)

instance readLayout : WellFormedLayout U24.readProgram where
  toLayout := unitLayout U24.readProgram
  no_overflow := by decide
  unique_labels := by decide

instance writeLayout : WellFormedLayout U24.writeProgram where
  toLayout := unitLayout U24.writeProgram
  no_overflow := by decide
  unique_labels := by decide

def u24Input : List UInt8 := [1, 2, 3]
def readContext : List UInt8 := context 272 0
def writeContext : List UInt8 := context 0x030201 272
def u24Frame : Mem 64 → Prop := Eq (([] : List UInt8).At 512#64) ⋆ frame u24Input

theorem read_call :
    SysV.Call 0 (Eq (readContext.At 16#64) ⋆
      (Eq (u24Input.At (qwordAt readContext 10)) ⋆ u24Frame))
      32768 (state readContext u24Input []) := by
  rw [show qwordAt readContext 10 = 272#64 by decide]
  exact call_owned _ _ _ (by decide) (by decide) (by decide)

theorem write_call :
    SysV.Call 0 (Eq (writeContext.At 16#64) ⋆
      (Eq (u24Input.At (qwordAt writeContext 11)) ⋆ u24Frame))
      32768 (state writeContext u24Input []) := by
  rw [show qwordAt writeContext 11 = 272#64 by decide]
  exact call_owned _ _ _ (by decide) (by decide) (by decide)

theorem state_argument (C B T : List UInt8) : (state C B T).regs.rdi.toBitVec = 16#64 := by
  change (16 : UInt64).toBitVec = 16#64
  decide

end SnappyAsm.X64.Frame.Concrete
