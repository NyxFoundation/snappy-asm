import SnappyAsm
import SnappyAsm.X64
import SnappyAsm.X64.Frame.Concrete
import Lean.Util.CollectAxioms

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec SnappyAsm.X64 SnappyAsm.X64.Frame Std.ExtHashMap

set_option maxRecDepth 8192

-- Keep these complete contracts independent of the theorem declarations.
-- A missing theorem or an added validity/success assumption must fail here.
section
local notation "readExe" => Kraken.Program.toExecutable U24.readProgram
local notation "writeExe" => Kraken.Program.toExecutable U24.writeProgram
local notation "crcExe" => Kraken.Program.toExecutable Crc.program

example [WellFormedLayout U24.readProgram]
    (C : List UInt8) (a b c : UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) :
    (readExe).ProcSpec ((readExe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 10)) ⋆ R)) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((writeResults C 0#64 (readU24 a b c) 3#64).At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 10)) ⋆ R)) ra s t ∧ t.regs.rax = 0) :=
  U24.readU24_spec C a b c p ra R hC

example [WellFormedLayout U24.writeProgram]
    (C : List UInt8) (a b c : UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) :
    (writeExe).ProcSpec ((writeExe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 11)) ⋆ R)) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C (U24.writeStatus (qwordAt C 10))
          (U24.writeCount (qwordAt C 10)) 0#64).At p) ⋆
          (Eq ((U24.writeOutput (qwordAt C 10) [a, b, c]).At (qwordAt C 11)) ⋆ R))
        ra s t ∧ t.regs.rax.toBitVec = U24.writeStatus (qwordAt C 10)) :=
  U24.writeU24_spec C a b c p ra R hC

example [WellFormedLayout Crc.program]
    (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat) :
    (crcExe).ProcSpec ((crcExe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((crcExe).addrOf 91).toBitVec) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((crcExe).addrOf 91).toBitVec) ⋆ R))) ra s t ∧ t.regs.rax = 0) :=
  Crc.maskedCrc32c_spec C B p ra R hC hB
end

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
