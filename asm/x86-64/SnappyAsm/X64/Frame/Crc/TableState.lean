import SnappyAsm.X64.Frame.Crc.NarrowSteps
import SnappyAsm.X64.Frame.Shifts
import SnappyAsm.Spec.CrcWords

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open SnappyAsm.Spec

/-- The paired lookup changes only these scratch registers and arithmetic flags. -/
def workSaved (s : MachineData) : MachineData :=
  { s with regs := { s.regs with rax := 0, rcx := 0, rdx := 0, r9 := 0, r10 := 0 }
           status := .mk false false false false false false }

def loopSaved (s : MachineData) : MachineData :=
  { workSaved s with regs := { (workSaved s).regs with rsi := 0, r11 := 0 } }

theorem loop_of_work {s t : MachineData} (h : workSaved s = workSaved t) :
    loopSaved s = loopSaved t := by
  have hh := congrArg loopSaved h
  exact hh

theorem saved_of_loop {s t : MachineData} (h : loopSaved s = loopSaved t) :
    saved s = saved t := by
  have hh := congrArg saved h
  exact hh

theorem byte_index_address (p : BitVec 64) (slice : Nat) (w : BitVec 64) :
    p + (w.setWidth 8).zeroExtend 64 * 4#64 + (Int64.ofNat (slice * 1024)).toBitVec =
      p + BitVec.ofNat 64 (4 * (256 * slice + (lowByte w).toNat)) := by
  have hb : (w.setWidth 8).zeroExtend 64 = BitVec.ofNat 64 (lowByte w).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [lowByte]
  rw [hb]
  simp only [Int64.ofNat, Int64.toBitVec,
    ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

end SnappyAsm.X64.Frame.Crc
