import SnappyAsm.X64.Block.Memory
import SnappyAsm.X64.Block.Program

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open Std.ExtHashMap

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
  {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem load_half_step {r a : Reg64} {d : Int64} (start : Nat)
    (code : P[i]? = some (ins (.movzx (w' := .W16)
      (.reg (.low r .W64)) (.mem (at_ a d)))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (room : start + 2 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (address : g.get64 a + d.toBitVec = p + .ofNat 64 start)
    (next : Runs ⟨stateOf s (g.set64 r
      ((BitVec.ofInt 16 (Int.ofBytes ((B.drop start).take 2))).zeroExtend 64)) f m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp g ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  simp only [Directive.interp, Instr.interp, Operation.interp,
    RegOrMem.interp, Kraken.Effects.All]
  change (MachineData.load (stateOf s g f m) _ .W16 _).All _
  rw [addr, load_sep (stateOf s g f m) _ .W16 _ _ _
    (slice_sep start 2 hm room bound) (slice_length B start 2 room),
    Kraken.Effects.All_require_read_access]
  exact next

theorem load_dword_step {r a : Reg64} {d : Int64} (start : Nat)
    (code : P[i]? = some (mov32 r (at_ a d)))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (room : start + 4 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (address : g.get64 a + d.toBitVec = p + .ofNat 64 start)
    (next : Runs ⟨stateOf s (g.set64 r
      ((BitVec.ofInt 32 (Int.ofBytes ((B.drop start).take 4))).zeroExtend 64)) f m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp g ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, Kraken.Effects.All]
  change (MachineData.load (stateOf s g f m) _ .W32 _).All _
  rw [addr, load_sep (stateOf s g f m) _ .W32 _ _ _
    (slice_sep start 4 hm room bound) (slice_length B start 4 room),
    Kraken.Effects.All_require_read_access]
  exact next

theorem load_word_step {r a : Reg64} {d : Int64} (start : Nat)
    (code : P[i]? = some (ins (.mov (.reg (.low r .W64)) (.mem (at_ a d)))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (room : start + 8 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (address : g.get64 a + d.toBitVec = p + .ofNat 64 start)
    (next : Runs ⟨stateOf s (g.set64 r
      (BitVec.ofInt 64 (Int.ofBytes ((B.drop start).take 8)))) f m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp g ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, Kraken.Effects.All]
  change (MachineData.load (stateOf s g f m) _ .W64 _).All _
  rw [addr, load_sep (stateOf s g f m) _ .W64 _ _ _
    (slice_sep start 8 hm room bound) (slice_length B start 8 room),
    Kraken.Effects.All_require_read_access]
  exact next

/-- Store an exact eight-byte sequence at any byte position, preserving the rest. -/
theorem store_word_step {r a : Reg64} {d : Int64} (start : Nat) (bytes : List UInt8)
    (code : P[i]? = some (ins (.mov (.mem (at_ a d)) (.reg (.low r .W64)))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (room : start + 8 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (len : bytes.length = 8)
    (address : g.get64 a + d.toBitVec = p + .ofNat 64 start)
    (value : g.get64 r = BitVec.ofInt 64 (Int.ofBytes bytes))
    (next : ∀ m', (m' =⋆ Eq ((replaceSlice B bytes start).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  rw [← get_low] at value
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, stateOf, value]
  change (MachineData.store (stateOf s g f m) _ (BitVec.ofInt 64 (Int.ofBytes bytes)) _).All _
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp g ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  rw [addr, store_sep (stateOf s g f m) _ .W64 _ _ _ _
    (slice_sep start 8 hm room bound) (slice_length B start 8 room),
    Kraken.Effects.All_require_write_access]
  have stored := Mem.storeInt_sep _ 8 _ _ m
    ⟨slice_sep start 8 hm room bound, slice_length B start 8 room⟩
    (BitVec.ofInt 64 (Int.ofBytes bytes)).toInt
  rw [word_bytes bytes len] at stored
  exact next _ (slice_join start 8 len stored room bound)

/-- Store an exact four-byte sequence at any byte position, preserving the rest. -/
theorem store_dword_step {r a : Reg64} {d : Int64} (start : Nat) (bytes : List UInt8)
    (code : P[i]? = some (.instr (.regular .W64 .W32 (.mov (.mem (at_ a d)) (.reg (.low r .W32))))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (room : start + 4 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (len : bytes.length = 4)
    (address : g.get64 a + d.toBitVec = p + .ofNat 64 start)
    (value : g.get (.low r .W32) = BitVec.ofInt 32 (Int.ofBytes bytes))
    (next : ∀ m', (m' =⋆ Eq ((replaceSlice B bytes start).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, stateOf, value]
  change (MachineData.store (stateOf s g f m) _ (BitVec.ofInt 32 (Int.ofBytes bytes)) _).All _
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp g ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  rw [addr, store_sep (stateOf s g f m) _ .W32 _ _ _ _
    (slice_sep start 4 hm room bound) (slice_length B start 4 room),
    Kraken.Effects.All_require_write_access]
  have stored := Mem.storeInt_sep _ 4 _ _ m
    ⟨slice_sep start 4 hm room bound, slice_length B start 4 room⟩
    (BitVec.ofInt 32 (Int.ofBytes bytes)).toInt
  rw [dword_bytes bytes len] at stored
  exact next _ (slice_join start 4 len stored room bound)

/-- Store an exact two-byte sequence at any byte position, preserving the rest. -/
theorem store_half_step {r a : Reg64} {d : Int64} (start : Nat) (bytes : List UInt8)
    (code : P[i]? = some (.instr (.regular .W64 .W16 (.mov (.mem (at_ a d)) (.reg (.low r .W16))))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (room : start + 2 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (len : bytes.length = 2)
    (address : g.get64 a + d.toBitVec = p + .ofNat 64 start)
    (value : g.get (.low r .W16) = BitVec.ofInt 16 (Int.ofBytes bytes))
    (next : ∀ m', (m' =⋆ Eq ((replaceSlice B bytes start).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  simp only [Directive.interp, Instr.interp, Kraken.Effects.All,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, stateOf, value]
  change (MachineData.store (stateOf s g f m) _ (BitVec.ofInt 16 (Int.ofBytes bytes)) _).All _
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp g ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  rw [addr, store_sep (stateOf s g f m) _ .W16 _ _ _ _
    (slice_sep start 2 hm room bound) (slice_length B start 2 room),
    Kraken.Effects.All_require_write_access]
  have stored := Mem.storeInt_sep _ 2 _ _ m
    ⟨slice_sep start 2 hm room bound, slice_length B start 2 room⟩
    (BitVec.ofInt 16 (Int.ofBytes bytes)).toInt
  rw [half_bytes bytes len] at stored
  exact next _ (slice_join start 2 len stored room bound)

/-- A one-byte write at an arbitrary byte position, with the same frame rule. -/
theorem store_byte_step {a : Reg64} {d : Int64} (start : Nat) (byte : UInt8)
    (code : P[i]? = some (.instr (.regular .W64 .W8
      (.mov (.mem (at_ a d)) (.reg .al)))))
    (hm : m =⋆ Eq (B.At p) ⋆ R) (room : start < B.length)
    (bound : B.length ≤ 2 ^ 64) (address : g.get64 a + d.toBitVec = p + .ofNat 64 start)
    (value : g.get .al = byte.toBitVec)
    (next : ∀ m', (m' =⋆ Eq ((replaceSlice B [byte] start).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have head : (B.drop start).take 1 = [B[start]] := by
    rw [List.drop_eq_getElem_cons room]; rfl
  have sliced := slice_sep start 1 hm (by omega) bound
  rw [head] at sliced
  refine Frame.store_head_step byte code sliced (by decide) address value ?_
  intro m' stored
  exact next m' (slice_join start 1 rfl stored (by omega) bound)

end

theorem replaceSlice_append (head tail bytes : List UInt8) (_room : bytes.length ≤ tail.length) :
    replaceSlice (head ++ tail) bytes head.length = head ++ bytes ++ tail.drop bytes.length := by
  unfold replaceSlice
  rw [List.take_left, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  simp only [Nat.add_sub_cancel_left, List.append_assoc]

end SnappyAsm.X64.Block
