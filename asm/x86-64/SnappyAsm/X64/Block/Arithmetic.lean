import SnappyAsm.X64.Block.MemorySteps
import SnappyAsm.X64.Frame.Shifts

namespace SnappyAsm.X64.Block

open Kraken.X64
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem address_gap (p : BitVec 64) (start finish : Nat) (ordered : start ≤ finish) :
    (p + .ofNat 64 finish) - (p + .ofNat 64 start) = .ofNat 64 (finish - start) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + .ofNat 64 finish = p + (.ofNat 64 (finish - start) + .ofNat 64 start) := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel ordered]
    _ = _ := by ac_rfl

theorem bytes_nat (bytes : List UInt8) : Int.ofBytes bytes = (littleEndian bytes : Int) := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    simp only [Int.ofBytes_cons, littleEndian, ih, Int.natCast_add, Int.natCast_mul]
    omega

theorem half_value (bytes : List UInt8) (len : bytes.length = 2) :
    (BitVec.ofInt 16 (Int.ofBytes bytes)).zeroExtend 64 =
      BitVec.ofNat 64 (littleEndian bytes) := by
  rw [bytes_nat, BitVec.ofInt_natCast]
  apply BitVec.setWidth_ofNat_of_le_of_lt (by decide)
  have bound := littleEndian_bound bytes
  simpa only [len] using bound

theorem dword_value (bytes : List UInt8) (len : bytes.length = 4) :
    (BitVec.ofInt 32 (Int.ofBytes bytes)).zeroExtend 64 =
      BitVec.ofNat 64 (littleEndian bytes) := by
  rw [bytes_nat, BitVec.ofInt_natCast]
  apply BitVec.setWidth_ofNat_of_le_of_lt (by decide)
  have bound := littleEndian_bound bytes
  simpa only [len] using bound

/-- Finite arithmetic facts are checked by the kernel for every tag byte. -/
theorem tag_fields (byte : UInt8) :
    ((BitVec.ofNat 64 byte.toNat) >>> 2 = .ofNat 64 (byte.toNat / 4)) ∧
    ((BitVec.ofNat 64 byte.toNat) &&& 3#64 = .ofNat 64 (byte.toNat % 4)) := by
  have all : ∀ value : Fin 256,
      ((BitVec.ofNat 64 value.val) >>> 2 = .ofNat 64 (value.val / 4)) ∧
      ((BitVec.ofNat 64 value.val) &&& 3#64 = .ofNat 64 (value.val % 4)) := by decide
  exact all ⟨byte.toNat, byte.toNat_lt⟩

section
open Kraken (WellFormedLayout)
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem shr2_step {a : Reg64}
    (code : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 2)))))
    (next : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a >>> 2)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  simpa [Kraken.Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using next _

end
end SnappyAsm.X64.Block
