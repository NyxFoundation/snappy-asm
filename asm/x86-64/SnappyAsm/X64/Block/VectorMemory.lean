import SnappyAsm.X64.Block.MemorySteps

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)

abbrev vectorLoad (a : Reg64) (d : Int64) : Directive :=
  .instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm0)) (.mem (at_ a d))))
abbrev vectorStore (a : Reg64) (d : Int64) : Directive :=
  .instr (.avx .W64 .W128 (.movdqu (.mem (at_ a d)) (.avx (.xmm .mm0))))

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem load_vector_step {a : Reg64} {d : Int64} (start : Nat)
    (code : P[i]? = some (vectorLoad a d))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) (room : start + 16 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (address : s.regs.get64 a + d.toBitVec = p + .ofNat 64 start)
    (next : Runs ⟨s.setAvxLegacyReg (.xmm .mm0)
      (BitVec.ofInt 128 (Int.ofBytes ((B.drop start).take 16))), (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  refine step_at code ?_
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp s.regs ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interp, MachineData.setAvxLegacy, Kraken.Effects.All]
  change (MachineData.loadAvx s _ .W128 _).All _
  rw [addr]
  refine Effects.All_loadAvx (by simp)
    (Mem.loadInt_sep _ _ 16 _ _ (slice_sep start 16 hm room bound)
      (slice_length B start 16 room) (by decide)) ?_
  exact next

theorem store_vector_step {a : Reg64} {d : Int64} (start : Nat) (bytes : List UInt8)
    (code : P[i]? = some (vectorStore a d))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) (room : start + 16 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (len : bytes.length = 16)
    (address : s.regs.get64 a + d.toBitVec = p + .ofNat 64 start)
    (value : s.zmms.get (.xmm .mm0) = BitVec.ofInt 128 (Int.ofBytes bytes))
    (next : ∀ m, (m =⋆ Eq ((replaceSlice B bytes start).At p) ⋆ R) →
      Runs ⟨{s with dmem := m}, (exe).addrOf (i + 1)⟩) : Runs ⟨s, (exe).addrOf i⟩ := by
  refine step_at code ?_
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp s.regs ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interp, MachineData.setAvxLegacy, Kraken.Effects.All, value]
  change (MachineData.storeAvx s _ (BitVec.ofInt 128 (Int.ofBytes bytes)) _).All _
  rw [addr]
  refine Effects.All_storeAvx (by simp)
    (Mem.loadInt_sep _ _ 16 _ _ (slice_sep start 16 hm room bound)
      (slice_length B start 16 room) (by decide)) ?_
  have stored := Mem.storeInt_sep _ 16 _ _ s.dmem
    ⟨slice_sep start 16 hm room bound, slice_length B start 16 room⟩
    (BitVec.ofInt 128 (Int.ofBytes bytes)).toInt
  have exactBytes : Int.toBytes 16 (BitVec.ofInt 128 (Int.ofBytes bytes)).toInt = bytes := by
    rw [BitVec.toInt_ofInt]
    exact Int.toBytes_bmod_ofBytes 16 bytes len
  rw [exactBytes] at stored
  exact next _ (slice_join start 16 len stored room bound)

end

theorem loaded_vector (s : MachineData) (value : BitVec 128) :
    (s.setAvxLegacyReg (.xmm .mm0) value).zmms.get (.xmm .mm0) = value := by
  simp only [MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get,
    RegZmms.get512, RegZmms.set512, AvxReg.base, BitVec.take]
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.setWidth_eq]
  exact BitVec.extractLsb'_append_eq_right

end SnappyAsm.X64.Block
