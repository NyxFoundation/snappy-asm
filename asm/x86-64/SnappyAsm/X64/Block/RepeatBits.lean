import SnappyAsm.X64.Block.CopyOne

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def broadcastByte (byte : UInt8) : BitVec 64 :=
  let x := BitVec.ofNat 64 byte.toNat
  let y := x ||| (x <<< 8)
  let z := y ||| (y <<< 16)
  z ||| (z <<< 32)

/-- Kernel calculation checks all 256 bytes, including their low-byte projection. -/
theorem broadcast_spec (byte : UInt8) :
    broadcastByte byte = BitVec.ofInt 64 (Int.ofBytes (List.replicate 8 byte)) ∧
    (broadcastByte byte).extractLsb' 0 8 = byte.toBitVec := by
  have checked : ∀ n : Fin 256,
      broadcastByte (UInt8.ofNat n.val) =
        BitVec.ofInt 64 (Int.ofBytes (List.replicate 8 (UInt8.ofNat n.val))) ∧
      (broadcastByte (UInt8.ofNat n.val)).extractLsb' 0 8 = (UInt8.ofNat n.val).toBitVec := by decide
  simpa only [UInt8.ofNat_toNat] using checked ⟨byte.toNat, byte.toNat_lt⟩

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem shl32_step {a : Reg64}
    (code : P[i]? = some (ins (.shl (.reg (.low a .W64)) (.imm8 (.int64 32)))))
    (next : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a <<< 32)) f' m,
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
