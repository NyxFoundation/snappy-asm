import SnappyAsm
import SnappyAsm.X64
import SnappyAsm.X64.Frame.Concrete
import SnappyAsm.X64.Frame.CrcFold.Concrete
import Lean.Util.CollectAxioms

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec SnappyAsm.Spec.Block SnappyAsm.X64 SnappyAsm.X64.Frame Std.ExtHashMap

set_option maxRecDepth 8192

-- Keep these complete contracts independent of the theorem declarations.
-- A missing theorem or an added validity/success assumption must fail here.
namespace SnappyAsm.Audit

-- Every contract below rests on this definition, which Kraken no longer provides.
example : @Kraken.Executable.ProcSpec = fun (e : Executable) (entry ra : Int64)
    (Pre : MachineData → Prop) (Post : MachineData → MachineData → Prop) =>
  ∀ t : MachineData, Pre t →
    Eventually (step1 e) (fun st => st.pc = ra ∧ Post t st.data) ⟨t, entry⟩ := rfl

def ReadContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C : List UInt8) (a b c : UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 10)) ⋆ R)) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((writeResults C 0#64 (readU24 a b c) 3#64).At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 10)) ⋆ R)) ra s t ∧ t.regs.rax = 0)

def WriteContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C : List UInt8) (a b c : UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 11)) ⋆ R)) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C (U24.writeStatus (qwordAt C 10))
          (U24.writeCount (qwordAt C 10)) 0#64).At p) ⋆
          (Eq ((U24.writeOutput (qwordAt C 10) [a, b, c]).At (qwordAt C 11)) ⋆ R))
        ra s t ∧ t.regs.rax.toBitVec = U24.writeStatus (qwordAt C 10))

def CrcContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((Kraken.Program.toExecutable P).addrOf 91).toBitVec) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((Kraken.Program.toExecutable P).addrOf 91).toBitVec) ⋆ R))) ra s t ∧ t.regs.rax = 0)

/-- The same promise as `CrcContract`; only the table is elsewhere. -/
def FoldContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((Kraken.Program.toExecutable P).addrOf 244).toBitVec) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((Kraken.Program.toExecutable P).addrOf 244).toBitVec) ⋆ R))) ra s t ∧ t.regs.rax = 0)

/-- As above, and the output, whatever it held, ends up as the input. -/
def FoldCopyContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B output : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat)
    (_hO : output.length = (qwordAt C 11).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (output.At (qwordAt C 12)) ⋆
          (Eq (crcTableBytes.At ((Kraken.Program.toExecutable P).addrOf 284).toBitVec) ⋆ R)))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ (Eq (B.At (qwordAt C 12)) ⋆
            (Eq (crcTableBytes.At ((Kraken.Program.toExecutable P).addrOf 284).toBitVec) ⋆ R)))) ra s t ∧
        t.regs.rax = 0)

def BlockLengthContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B : List UInt8) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((Block.Length.resultContext C B).At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s t ∧
        t.regs.rax.toBitVec = .ofNat 64 (Block.Length.result B).1)

/-- The output buffer keeps its bytes from the declared length on, and starts with the completed
tags. After success it is exactly the decoded bytes and the old rest. -/
def BlockContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B output : List UInt8) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat)
    (_hO : output.length = (qwordAt C 13).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (output.At (qwordAt C 12)) ⋆
          (Eq (tagTableBytes.At ((Kraken.Program.toExecutable P).addrOf 535).toBitVec) ⋆ R)))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => (∃ final,
        (final.length = output.length ∧
          final.take (decode B (qwordAt C 13).toNat).output.length =
            (decode B (qwordAt C 13).toNat).output ∧
          final.drop (writable B (qwordAt C 13).toNat) =
            output.drop (writable B (qwordAt C 13).toNat) ∧
          ((decode B (qwordAt C 13).toNat).status = .ok →
            final = (decode B (qwordAt C 13).toNat).output ++
              output.drop (decode B (qwordAt C 13).toNat).output.length)) ∧
        SysV.Ret 0 (Eq ((Block.resultContext C B).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ (Eq (final.At (qwordAt C 12)) ⋆
            (Eq (tagTableBytes.At ((Kraken.Program.toExecutable P).addrOf 535).toBitVec) ⋆ R))))
          ra s t) ∧
        t.regs.rax.toBitVec = .ofNat 64 (decode B (qwordAt C 13).toNat).status.code)

theorem block_checked : BlockContract Block.program := by
  intro layout C B output p ra R hC hB hO s call
  refine eventually_weaken _ _ _ _ ?_ (Block.decompressBlock_spec C B output p ra R hC hB hO s call)
  rintro st ⟨pc, ⟨final, decoded, returned⟩, status⟩
  exact ⟨pc, ⟨final, ⟨decoded.size, decoded.produced, decoded.beyond, decoded.exact⟩, returned⟩,
    status⟩

structure CertifiedEntrypoint where
  entry : Exports.Entry
  contract : Program → Prop
  checked : contract entry.2.2

def certifiedEntrypoints : List CertifiedEntrypoint :=
  [⟨("read-u24", U24.readSymbol, U24.readProgram), ReadContract, @U24.readU24_spec⟩,
   ⟨("write-u24", U24.writeSymbol, U24.writeProgram), WriteContract, @U24.writeU24_spec⟩,
   ⟨("masked-crc32c", Crc.symbol, Crc.program), CrcContract, @Crc.maskedCrc32c_spec⟩,
   ⟨("masked-crc32c-clmul", CrcFold.symbol false, CrcFold.program false), FoldContract,
     @CrcFold.maskedCrc32c_spec⟩,
   ⟨("copy-crc32c-clmul", CrcFold.symbol true, CrcFold.program true), FoldCopyContract,
     @CrcFold.copyCrc32c_spec⟩,
   ⟨("block-length", Block.Length.symbol, Block.Length.program), BlockLengthContract,
     @Block.Length.blockLength_spec⟩,
   ⟨("decompress-block", Block.symbol, Block.program), BlockContract, @block_checked⟩]

-- Every emitted name/program has exactly the independently typed certificate above.
example : Exports.entries = certifiedEntrypoints.map (·.entry) := rfl

end SnappyAsm.Audit

-- Apply each actual final theorem to a fully constructed call and concrete layout.
-- These examples cover nonempty input, successful output, table and frame ownership.
section
open Concrete
local notation "readExe" => Kraken.Program.toExecutable U24.readProgram
local notation "writeExe" => Kraken.Program.toExecutable U24.writeProgram
local notation "crcExe" => Kraken.Program.toExecutable Crc.program

example : Eventually (step1 readExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax = 0)
    ⟨state readContext u24Input [], (readExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((U24.readU24_spec readContext 1 2 3 16#64 32768
    u24Frame (by decide)) _ ⟨read_call, state_argument _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status⟩

example : Eventually (step1 writeExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax.toBitVec = 0#64)
    ⟨state writeContext u24Input [], (writeExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((U24.writeU24_spec writeContext 1 2 3 16#64 32768
    u24Frame (by decide)) _ ⟨write_call, state_argument _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status.trans (by decide)⟩

example : Eventually (step1 crcExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax = 0)
    ⟨state crcContext crcInput crcTableBytes, (crcExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((Crc.maskedCrc32c_spec crcContext crcInput 16#64 32768
    (frame crcInput) (by decide) (by decide)) _ ⟨crc_call, state_argument _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status⟩
end

section
open CrcFold.Concrete
local notation "foldExe" => Kraken.Program.toExecutable (CrcFold.program false)
local notation "copyExe" => Kraken.Program.toExecutable (CrcFold.program true)

example : Eventually (step1 foldExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax = 0)
    ⟨state (context 200 0) input [] crcTableBytes, (foldExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((CrcFold.maskedCrc32c_spec (context 200 0) input 16#64 32768
    checksumFrame (by decide) (by decide)) _ ⟨checksum_call, state_argument _ _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status⟩

example : Eventually (step1 copyExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax = 0)
    ⟨state (context 200 472) input output crcTableBytes, (copyExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((CrcFold.copyCrc32c_spec (context 200 472) input output 16#64
    32768 copyFrame (by decide) (by decide) (by decide)) _ ⟨copy_call, state_argument _ _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status⟩
end

section
open Block.Concrete
local notation "lengthExe" => Kraken.Program.toExecutable Block.Length.program
local notation "blockExe" => Kraken.Program.toExecutable Block.program

example : Eventually (step1 lengthExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax.toBitVec = 0#64)
    ⟨Concrete.state context input output, (lengthExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((Block.Length.blockLength_spec context input 16#64 32768
    lengthFrame (by decide) (by decide)) _ ⟨length_call, Concrete.state_argument _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status.trans (by decide)⟩

example : Eventually (step1 blockExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax.toBitVec = 0#64)
    ⟨blockState blockContext block blockOutput tagTableBytes, (blockExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((Block.decompressBlock_spec blockContext block blockOutput
    16#64 32768 blockFrame (by decide) (by decide) (by decide)) _
      ⟨block_call, block_argument _ _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  refine ⟨pc, status.trans ?_⟩
  rw [show (qwordAt blockContext 13).toNat = 208 by decide, block_result.1]
  rfl
end

open Lean in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let env ← getEnv
  let imported := env.allImportedModuleNames.map toString
  for root in #["lean", "asm/x86-64"] do
    let root : System.FilePath := root
    for path in ← root.walkDir do
      if path.extension == some "lean" then
        let parts := (path.withExtension "").components.drop root.components.length
        let name := String.intercalate "." parts
        unless imported.contains name do
          throwError "Unaudited Lean module: {name} ({path})"
  let mut audited : Nat := 0
  for (name, info) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`SnappyAsm).isPrefixOf userName then
      if let .axiomInfo _ := info then
        throwError "New Snappy axiom declaration: {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected axiom in {name}: {dependency}"
      audited := audited + 1
  if audited = 0 then
    throwError "No Snappy declarations were audited"
  logInfo m!"Audited {audited} Snappy declarations"
