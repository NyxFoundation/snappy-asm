import SnappyAsm
import SnappyAsm.X64
import SnappyAsm.X64.Frame.Concrete
import SnappyAsm.X64.Frame.CrcFold.Concrete
import SnappyAsm.Spec.Receive.Example
import SnappyAsm.X64.Receive.Calls
import SnappyAsm.X64.Receive.Concrete
import Lean.Util.CollectAxioms

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec SnappyAsm.Spec.Block SnappyAsm.X64 SnappyAsm.X64.Frame Std.ExtHashMap

set_option maxRecDepth 8192

-- Keep these complete contracts independent of the theorem declarations.
-- A missing theorem or an added validity/success assumption must fail here.
namespace SnappyAsm.Audit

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

/-- The same promise as `CrcContract`, without a table: the caller owns its own regions only. -/
def FoldContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s t ∧ t.regs.rax = 0)

/-- As above, and the output, whatever it held, ends up as the input. -/
def FoldCopyContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B output : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (_hC : C.length = 256) (_hB : B.length = (qwordAt C 11).toNat)
    (_hO : output.length = (qwordAt C 11).toNat),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (output.At (qwordAt C 12)) ⋆ R))) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ (Eq (B.At (qwordAt C 12)) ⋆ R))) ra s t ∧ t.regs.rax = 0)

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

/-- The context has the state in words 0-7, and the input, its size, the output and its capacity in
words 8-11. What the call answers is `Receive.step` on that state, that input and that capacity. -/
def ReceiveStepContract (P : Program) : Prop :=
  ∀ [WellFormedLayout P]
    (C B output : List UInt8) (s : Receive.State) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (_hC : C.length = 352)
    (_state : qwordAt C 0 = (match s.phase with | .length => 0#64 | .header => 1#64 | .body => 2#64) ∧
      qwordAt C 1 = .ofNat 64 s.cap ∧ qwordAt C 2 = .ofNat 64 s.declared ∧
      qwordAt C 3 = .ofNat 64 s.index ∧ qwordAt C 4 = .ofNat 64 s.produced ∧
      qwordAt C 5 = .ofNat 64 s.total ∧ qwordAt C 6 = .ofNat 64 s.kind)
    (_valid : Receive.Valid s B.length) (_hB : B.length = (qwordAt C 9).toNat)
    (_hO : output.length = (qwordAt C 11).toNat) (_verified : s.produced ≤ output.length),
    (Kraken.Program.toExecutable P).ProcSpec ((Kraken.Program.toExecutable P).addrOf 0) ra
      (fun t => SysV.Call 16 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆ (Eq (output.At (qwordAt C 10)) ⋆
        (Eq (tagTableBytes.At ((Kraken.Program.toExecutable P).addrOf 1366).toBitVec) ⋆ R)))) ra t ∧
        t.regs.rdi.toBitVec = p)
      (fun t u => ∃ C' final : List UInt8, C'.length = 352 ∧
        (final.length = output.length ∧ final.take s.produced = output.take s.produced ∧
          final.drop s.declared = output.drop s.declared) ∧
        (match Receive.step s B output.length with
          | .input next need bytes => u.regs.rax.toBitVec = 1#64 ∧ Receive.Encodes C' next ∧
              qwordAt C' 7 = .ofNat 64 need ∧ (final.drop s.produced).take bytes.length = bytes
          | .room need => u.regs.rax.toBitVec = 2#64 ∧ Receive.Encodes C' s ∧
              qwordAt C' 7 = .ofNat 64 need ∧ final = output
          | .done next bytes => u.regs.rax.toBitVec = 0#64 ∧ qwordAt C' 4 = .ofNat 64 next.produced ∧
              (final.drop s.produced).take bytes.length = bytes
          | .rejected => u.regs.rax.toBitVec = 3#64) ∧
        SysV.Ret 16 (Eq (C'.At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆ (Eq (final.At (qwordAt C 10)) ⋆
          (Eq (tagTableBytes.At ((Kraken.Program.toExecutable P).addrOf 1366).toBitVec) ⋆ R)))) ra t u)

theorem receive_checked : ReceiveStepContract Receive.program := by
  intro layout C B output s p ra R hC state valid hB hO verified t call
  obtain ⟨phase, cap, declared, index, produced, total, kind⟩ := state
  have encodes : Receive.Encodes C s :=
    ⟨phase.trans (by cases s.phase <;> rfl), ⟨cap, declared, index, produced, total, kind⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (Receive.receiveStep_spec C B output s p ra R hC encodes valid hB hO verified t call)
  rintro st ⟨pc, C', final, size, untouched, answers, returned⟩
  refine ⟨pc, C', final, size, ⟨untouched.size, untouched.verified, untouched.beyond⟩, ?_, returned⟩
  unfold Receive.Answers at answers
  cases h : Receive.step s B output.length <;> rw [h] at answers <;> exact answers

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
   ⟨("decompress-block", Block.symbol, Block.program), BlockContract, @block_checked⟩,
   ⟨("receive-step", Receive.symbol, Receive.program), ReceiveStepContract, @receive_checked⟩]

-- Every emitted name/program has exactly the independently typed certificate above.
example : Exports.entries = certifiedEntrypoints.map (·.entry) := rfl

/-- The final theorems themselves. Their statements and the contracts above say the same, and both
are roots of the inventory below. -/
def finalTheorems : List Lean.Name :=
  [``U24.readU24_spec, ``U24.writeU24_spec, ``Crc.maskedCrc32c_spec, ``CrcFold.maskedCrc32c_spec,
   ``CrcFold.copyCrc32c_spec, ``Block.Length.blockLength_spec, ``Block.decompressBlock_spec,
   ``SnappyAsm.X64.Receive.receiveStep_spec]

example : finalTheorems.length = certifiedEntrypoints.length := rfl

/-! ### The receive step as a function

Running the step over a stream finds exactly the messages that the grammar `Receive.Message`
describes. The contracts are about any way to receive, and name the one that is certified. -/

abbrev Receiver := Nat → List UInt8 → Receive.Outcome

/-- It ends with `data` and `rest` if and only if the stream is a message and then `rest`. -/
def DoneContract (receive : Receiver) : Prop :=
  ∀ cap, cap < 2 ^ 64 → ∀ stream data rest : List UInt8,
    receive cap stream = .done data rest ↔
      ∃ wire, stream = wire ++ rest ∧ Receive.Message cap data wire

/-- While it waits, the bytes it lacks belong to every message that starts like the stream. -/
def WaitingContract (receive : Receiver) : Prop :=
  ∀ cap, cap < 2 ^ 64 → ∀ (stream output pending : List UInt8) (s : Receive.State) (need : Nat),
    receive cap stream = .waiting s need output pending →
    ∀ data more : List UInt8, Receive.Message cap data (stream ++ more) →
      need ≤ pending.length + more.length

/-- What it refuses neither starts a message nor has one at its start. -/
def RejectedContract (receive : Receiver) : Prop :=
  ∀ cap, cap < 2 ^ 64 → ∀ stream : List UInt8, receive cap stream = .rejected →
    ∀ data wire more rest : List UInt8, stream ++ more = wire ++ rest →
      ¬ Receive.Message cap data wire

/-- While it waits, a unit is incomplete, is no longer than a frame body, and the output is within
the message. -/
def LimitsContract (receive : Receiver) : Prop :=
  ∀ cap, cap < 2 ^ 63 → ∀ (stream output pending : List UInt8) (s : Receive.State) (need : Nat),
    receive cap stream = .waiting s need output pending →
      Receive.Valid s need ∧ pending.length < need ∧ output.length ≤ s.declared

/-- Whatever room each call of the step is given, and however often one is repeated for want of room,
the calls end as `receive` does. -/
def CallsContract (receive : Receiver) : Prop :=
  ∀ cap, cap < 2 ^ 63 → ∀ (stream : List UInt8) (outcome : Receive.Outcome),
    Receive.Calls (Receive.start cap) 1 [] stream outcome ↔ receive cap stream = outcome

/-- After the bytes of a length, and before any frame, the state says how long the message is. -/
def LengthContract (receive : Receiver) : Prop :=
  ∀ cap, cap < 2 ^ 64 → ∀ (size : List UInt8) (n : Nat), Receive.Length size n → n ≤ cap →
    ∀ more : List UInt8, ∃ s : Receive.State, s.phase = .header ∧ s.declared = n ∧ s.produced = 0 ∧
      s.total = 0 ∧ receive cap (size ++ more) = Receive.run s 4 [] more

/-- What one call of the step says and keeps, from a valid state, its unit of input and an output
with room for the verified bytes. -/
def StepContract (step : Receive.State → List UInt8 → Nat → Receive.Reply) : Prop :=
  ∀ (s : Receive.State) (input : List UInt8) (capacity : Nat), Receive.Valid s input.length →
    s.produced ≤ capacity →
    match step s input capacity with
    | .input s' need bytes =>
      Receive.Valid s' need ∧ s'.cap = s.cap ∧ s'.produced = s.produced + bytes.length ∧
        s.produced + bytes.length ≤ capacity ∧ (s.phase ≠ .length → s'.declared = s.declared)
    | .room need => capacity < need ∧ s.produced < need ∧ need ≤ s.declared ∧ need ≤ s.produced + 65536 ∧
        ∀ more, need ≤ more → ∀ n, step s input more ≠ .room n
    | .done s' bytes => s.produced + bytes.length = s.declared ∧ s.declared ≤ s.cap ∧
        s.declared ≤ capacity ∧ s'.produced = s.declared
    | .rejected => True

structure CertifiedReceiver where
  receive : Receiver
  done : DoneContract receive
  waiting : WaitingContract receive
  rejected : RejectedContract receive
  limits : LimitsContract receive
  calls : CallsContract receive
  step : StepContract Receive.step
  length : LengthContract receive

def certifiedReceiver : CertifiedReceiver :=
  ⟨Receive.receive, Receive.receive_done, Receive.receive_waiting, Receive.receive_rejected,
    Receive.receive_limits, Receive.receive_calls, Receive.receive_step,
    Receive.receive_length⟩

/-! ### One native call after the other

What `ReceiveStepContract` asks of a call holds for the first one and, after an answer that wants
another, for that one. The caller writes words 8 to 11 in between. -/

/-- The context has state `s`, which is valid for `size` bytes of input and an output of `capacity`. -/
def Ready (C : List UInt8) (s : Receive.State) (size capacity : Nat) : Prop :=
  C.length = 352 ∧ Receive.Encodes C s ∧ Receive.Valid s size ∧ s.produced ≤ capacity

/-- Words 8 to 11 may have changed, and only they. -/
def CallerWrote (C C' : List UInt8) : Prop :=
  C'.length = C.length ∧ ∀ j < 8, qwordAt C' j = qwordAt C j

def FirstCallContract : Prop :=
  ∀ (C : List UInt8) (cap capacity : Nat), C.length = 352 → cap < 2 ^ 63 → qwordAt C 0 = 0#64 →
    qwordAt C 1 = .ofNat 64 cap → (∀ j < 7, 2 ≤ j → qwordAt C j = 0#64) →
    Ready C (Receive.start cap) 1 capacity

def NextCallContract : Prop :=
  ∀ (C C' O O' B : List UInt8) (s : Receive.State) (code : BitVec 64), C.length = 352 →
    Receive.Valid s B.length → s.produced ≤ O.length → Receive.Untouched s O O' →
    Receive.Answers s O (Receive.step s B O.length) code C O' → CallerWrote C C' →
    (code = 1#64 → ∃ s' : Receive.State, Ready C' s' (qwordAt C 7).toNat O'.length) ∧
      (code = 2#64 → ∀ capacity, O.length ≤ capacity → Ready C' s B.length capacity)

structure CertifiedCalls where
  first : FirstCallContract
  next : NextCallContract

theorem first_call_checked : FirstCallContract := by
  intro C cap capacity hC hcap zero word zeros
  obtain ⟨encodes, valid, nothing⟩ := Receive.first_call C cap hcap word fun j small other => by
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl : j = 0 := by omega
      exact zero
    · exact zeros j small h
  exact ⟨hC, encodes, valid, by rw [nothing]; exact Nat.zero_le _⟩

theorem next_call_checked : NextCallContract := by
  intro C C' O O' B s code hC valid room untouched answers ⟨size, same⟩
  obtain ⟨more, again⟩ := Receive.next_call C C' O O' B s code valid room untouched answers same
  refine ⟨fun one => ?_, fun two capacity wider =>
    ⟨size.trans hC, again two, valid, Nat.le_trans room wider⟩⟩
  obtain ⟨s', encodes, valid', fits⟩ := more one
  exact ⟨s', size.trans hC, encodes, valid', fits⟩

theorem certifiedCalls : CertifiedCalls := ⟨first_call_checked, next_call_checked⟩

def callTheorems : List Lean.Name :=
  [``SnappyAsm.X64.Receive.first_call, ``SnappyAsm.X64.Receive.next_call]

def receiveTheorems : List Lean.Name :=
  [``Receive.receive_done, ``Receive.receive_waiting, ``Receive.receive_rejected,
   ``Receive.receive_limits, ``Receive.receive_calls, ``Receive.receive_step,
   ``Receive.receive_length]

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
    ⟨state (context 205 0) input [], (foldExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((CrcFold.maskedCrc32c_spec (context 205 0) input 16#64 32768
    checksumFrame (by decide) (by decide)) _ ⟨checksum_call, state_argument _ _ _⟩)
  rintro st ⟨pc, _, status⟩
  exact ⟨pc, status⟩

example : Eventually (step1 copyExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax = 0)
    ⟨state (context 205 477) input output, (copyExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((CrcFold.copyCrc32c_spec (context 205 477) input output 16#64
    32768 copyFrame (by decide) (by decide) (by decide)) _ ⟨copy_call, state_argument _ _ _⟩)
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

section
open Receive.Concrete
local notation "stepExe" => Kraken.Program.toExecutable Receive.program

-- The body of a compressed frame: twelve bytes of output, and the next header is wanted.
example : Eventually (step1 stepExe)
    (fun st => st.pc = 32768 ∧ st.data.regs.rax.toBitVec = 1#64 ∧ ∃ (final : List UInt8)
      (R : Mem 64 → Prop), final.length = 15 ∧
      final.take 12 = Receive.Example.text.take 12 ∧ (st.data.dmem =⋆ Eq (final.At 4476#64) ⋆ R))
    ⟨Receive.Concrete.state, (stepExe).addrOf 0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((Receive.receiveStep_spec Receive.Concrete.context
    Receive.Concrete.input Receive.Concrete.output before 4112#64 32768 Receive.Concrete.frame
    context_length context_holds before_valid (by decide +kernel) (by decide +kernel) (by decide)) _
    ⟨receive_call, argument⟩)
  rintro st ⟨pc, C', final, -, untouched, answers, -, -, -, memory⟩
  rw [reply] at answers
  obtain ⟨one, -, -, written⟩ := answers
  rw [show qwordAt Receive.Concrete.context 10 = 4476#64 by decide +kernel,
    sep_comm_l (Eq (Receive.Concrete.input.At _)), sep_comm_l (Eq (C'.At _)), sep_comm_l (Reserve _ _),
    sep_comm_l (Owned _ _)] at memory
  exact ⟨pc, one, final, _, untouched.size, written, memory⟩
end

-- A message in a compressed and an uncompressed frame is received through the theorem, with the
-- byte after it left. One byte less in the cap refuses it.
example : Receive.receive 15 (Receive.Example.wire ++ [0x51]) = .done Receive.Example.text [0x51] :=
  Receive.Example.received [0x51]
example (data rest : List UInt8) : Receive.receive 14 Receive.Example.wire ≠ .done data rest :=
  Receive.Example.refused data rest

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

/-! ## The definitions the contracts are made of

A contract that names a definition says less when that definition gets weaker, and nothing above
notices. So every definition of this repository that a final statement reaches is written out here,
and `check_contract_lock.py` compares it with `contracts.lock`. Definitions of Kraken and Lean are
fixed by the revisions in that file. -/

namespace SnappyAsm.Audit.Inventory
open Lean

/-- An expression as numbered lines, one for each different subterm. Names of bound variables and
universe parameters are left out, and so are proofs that are theorems. -/
structure Writer where
  find : Name → Option ConstantInfo
  parameters : List Name
  seen : Std.HashMap Expr Nat := {}
  lines : Array String := #[]
  constants : NameSet := {}

abbrev Write := StateM Writer

def Write.level (parameters : List Name) : Level → String
  | .zero => "0"
  | .succ l => s!"(+ {Write.level parameters l})"
  | .max a b => s!"(max {Write.level parameters a} {Write.level parameters b})"
  | .imax a b => s!"(imax {Write.level parameters a} {Write.level parameters b})"
  | .param name => s!"u{parameters.idxOf name}"
  | .mvar _ => "?"

def Write.constant (name : Name) : Write Unit :=
  modify fun s => {s with constants := s.constants.insert name}

partial def Write.expression (e : Expr) : Write Nat := do
  if let .mdata _ inner := e then return ← Write.expression inner
  if let some index := (← get).seen[e]? then return index
  let line ← match e with
    | .bvar index => pure s!"bound {index}"
    | .sort level => return ← finish (s!"sort {Write.level (← get).parameters level}")
    | .const name levels =>
      if let some (.thmInfo _) := (← get).find name then pure "proof" else
        Write.constant name
        pure s!"constant {name} {levels.map (Write.level (← get).parameters)}"
    | .app f a => pure s!"apply {← Write.expression f} {← Write.expression a}"
    | .lam _ t b _ => pure s!"function {← Write.expression t} {← Write.expression b}"
    | .forallE _ t b _ => pure s!"forall {← Write.expression t} {← Write.expression b}"
    | .letE _ t v b _ =>
      pure s!"let {← Write.expression t} {← Write.expression v} {← Write.expression b}"
    | .lit (.natVal n) => pure s!"number {n}"
    | .lit (.strVal text) => pure s!"text {repr text}"
    | .proj name index e =>
      Write.constant name
      pure s!"field {name} {index} {← Write.expression e}"
    | _ => pure "open term"
  finish line
where
  finish (line : String) : Write Nat := do
    let index := (← get).lines.size
    modify fun s => {s with seen := s.seen.insert e index, lines := s.lines.push line}
    return index

/-- What a declaration says, and the constants it says it with. -/
def content (find : Name → Option ConstantInfo) (info : ConstantInfo) : String × String × NameSet :=
  let write : Write String := do
    let type ← Write.expression info.type
    match info with
    | .defnInfo d => return s!"definition {type} {← Write.expression d.value}"
    | .opaqueInfo d => return s!"opaque {type} {← Write.expression d.value}"
    | .thmInfo _ => return s!"theorem {type}"
    | .axiomInfo _ => return s!"axiom {type}"
    | .quotInfo _ => return s!"quotient {type}"
    | .inductInfo d =>
      d.ctors.forM Write.constant
      return s!"inductive {type} {d.numParams} {d.numIndices} {d.ctors}"
    | .ctorInfo d =>
      Write.constant d.induct
      return s!"constructor {type} {d.induct} {d.cidx} {d.numParams} {d.numFields}"
    | .recInfo d =>
      let rules ← d.rules.mapM fun rule => do
        Write.constant rule.ctor
        return s!"({rule.ctor} {rule.nfields} {← Write.expression rule.rhs})"
      return s!"recursor {type} {d.numParams} {d.numIndices} {d.numMotives} {d.numMinors} {rules}"
  let (last, state) := write.run {find, parameters := info.levelParams}
  let kind := (last.takeWhile (· != ' ')).toString
  (kind, "\n".intercalate (state.lines.push last).toList, state.constants)

structure Item where
  kind : String
  content : String
  deriving BEq

/-- Everything `owned` that the roots reach, with its content. -/
partial def collect (find : Name → Option ConstantInfo) (owned : Name → Bool) (roots : List Name) :
    Std.TreeMap String Item × NameSet := Id.run do
  let mut found : Std.TreeMap String Item := {}
  let mut names : NameSet := {}
  let mut pending := roots
  while h : pending ≠ [] do
    let name := pending.head h
    pending := pending.tail
    if names.contains name then continue
    names := names.insert name
    if let some info := find name then
      let (kind, text, constants) := content find info
      found := found.insert name.toString ⟨kind, text⟩
      for next in constants do
        if owned next && !names.contains next then pending := next :: pending
  return (found, names)

/-- The same declaration saying as little as its form allows. -/
def weakened (info : ConstantInfo) : ConstantInfo :=
  let rec weakest : Expr → Expr
    | .forallE n t b i => .lam n t (weakest b) i
    | .sort .zero => mkConst ``True
    | _ => mkConst ``PUnit.unit [1]
  match info with
  | .defnInfo d => .defnInfo {d with value := weakest d.type}
  | .opaqueInfo d => .opaqueInfo {d with value := weakest d.type}
  | .inductInfo d => .inductInfo {d with ctors := d.ctors.drop 1}
  | .ctorInfo d => .ctorInfo {d with type := mkConst ``True}
  | .recInfo d => .recInfo {d with rules := d.rules.drop 1}
  | .thmInfo d => .thmInfo {d with type := mkConst ``True}
  | other => other

/-- The constants of a declaration as Lean itself lists them, to check the writer against. -/
def expected (find : Name → Option ConstantInfo) (info : ConstantInfo) : NameSet := Id.run do
  let mut used : NameSet := info.type.getUsedConstantsAsSet
  if let .defnInfo d := info then used := used.union d.value.getUsedConstantsAsSet
  if let .opaqueInfo d := info then used := used.union d.value.getUsedConstantsAsSet
  return used.filter fun name => !(find name matches some (.thmInfo _))

def json (items : Std.TreeMap String Item) : Json :=
  Json.mkObj <| items.toList.map fun (name, item) =>
    (name, Json.arr #[item.kind, item.content])

run_cmd do
  let some path ← IO.getEnv "SNAPPY_CONTRACT_INVENTORY" | return
  let env ← getEnv
  let find (name : Name) := env.find? name
  let owned (name : Name) : Bool := match env.getModuleIdxFor? name with
    | some index => (`SnappyAsm).isPrefixOf env.header.moduleNames[index.toNat]!
    | none => true
  let roots := ``certifiedEntrypoints :: ``certifiedReceiver :: ``certifiedCalls ::
    finalTheorems ++ receiveTheorems ++ callTheorems
  let (items, names) := collect find owned roots
  for name in names do
    let some info := find name | throwError "Unknown constant {name}"
    if info matches .axiomInfo _ then throwError "Axiom in a contract: {name}"
    let missed := (expected find info).filter fun used => owned used && !names.contains used
    unless missed.isEmpty do throwError "The inventory misses {missed.toList} of {name}"
  -- With `all`, weaken each definition in turn and say how the inventory changes.
  let mut changes : Array Json := #[]
  if (← IO.getEnv "SNAPPY_CONTRACT_WEAKEN") == some "all" then
    for name in names do
      let changed (other : Name) := if other == name then (find name).map weakened else find other
      let (after, _) := collect changed owned roots
      let new := after.filter fun key item => items[key]? != some item
      let gone := items.keys.filter fun key => !after.contains key
      changes := changes.push <| Json.mkObj
        [("name", name.toString), ("changed", json new), ("gone", toJson gone)]
  IO.FS.writeFile path <| Json.compress <| Json.mkObj [("items", json items), ("changes", .arr changes)]
  logInfo m!"The contracts are made of {items.size} declarations of this repository"

end SnappyAsm.Audit.Inventory
