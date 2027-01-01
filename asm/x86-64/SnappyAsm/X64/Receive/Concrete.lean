import SnappyAsm.X64.Receive.Correctness
import SnappyAsm.X64.Block.Concrete
import SnappyAsm.Spec.Receive.Example

/-! # A constructed call of the step

The compressed frame of the message in `Spec/Receive/Example.lean` arrives: three numbers in the
state say that its body is next. Sixteen bytes of stack, the return address, the context, the body,
an output of the message's size, the table and eight bytes of the caller lie one after the other in
memory. The decoder and the checksum are called. -/

namespace SnappyAsm.X64.Receive.Concrete

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec SnappyAsm.Spec.Receive Std.ExtHashMap
open Frame.Concrete (retBytes)

set_option maxRecDepth 10000

def before : State := ⟨.body, 15, 15, 0, 0, 26, 0⟩
def after : State := ⟨.header, 15, 15, 0, 12, 26, 0⟩
def input : List UInt8 := [0, 13, 101, 70, 12, 8, 97, 98, 99, 34, 3, 0]
def output : List UInt8 := List.replicate 15 0xa5
def spare : List UInt8 := List.replicate 16 0x3c
def guard : List UInt8 := List.replicate 8 0x5a
def context : List UInt8 :=
  ([2, 15, 15, 0, 0, 26, 0, 12, 4464, 12, 4476, 15].flatMap fun n => Nat.toBytes 8 n) ++ List.replicate 256 0

theorem context_length : context.length = 352 := by decide +kernel

theorem context_holds : Encodes context before := by
  refine ⟨by decide +kernel, ?_⟩
  constructor <;> decide +kernel

theorem before_valid : Valid before input.length := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [before]
  decide

/-- The frame decodes to twelve bytes, and three are missing: the next header is wanted. -/
theorem reply : step before input output.length = .input after 4 (Receive.Example.text.take 12) := by
  decide +kernel

def codeStart : Int64 := 3217

/-- The bytes of a directive in this layout. -/
def width : Directive → Nat
  | .instr _ | .nop _ | .nops _ => 1
  | .byteArray bytes => bytes.size
  | .word bytes _ => bytes
  | .label _ | .align _ _ => 0

def noPadding : Directive → Bool
  | .nops _ => false
  | _ => true

/-- The sizes come from the directives alone, so that no index has to be looked up again. -/
theorem widths (P : Program) (plain : P.all noPadding = true) (start : Int64) (n : Nat) :
    letI := Frame.CrcFold.Concrete.layoutAt start P
    ((P.take n).mapIdx fun i _ => Kraken.Layout.size (p := P) i) = (P.take n).map width := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx, List.getElem?_map]
  cases h : (P.take n)[i]? with
  | none => rfl
  | some d =>
    have at_i : P[i]? = some d := by
      rw [List.getElem?_take] at h
      split at h
      · exact h
      · cases h
    have allowed := List.all_eq_true.mp plain d (List.mem_of_getElem? at_i)
    simp only [Option.map_some, Kraken.Layout.size, at_i, Option.some.injEq]
    cases d <;> first | rfl | cases allowed

/-- Everything but the table. -/
def wholeCode : Program :=
  stepCode ++ (Frame.CrcFold.program false ++ (Frame.CrcFold.program true ++ Block.code))

theorem whole_code : wholeCode ++ [.byteArray ⟨Spec.Block.tagTableBytes.toArray⟩] = program := by
  simp only [wholeCode, program, Block.program, List.append_assoc]

theorem plain : program.all noPadding = true := by decide +kernel

set_option maxHeartbeats 4000000 in
instance layout : WellFormedLayout program where
  toLayout := Frame.CrcFold.Concrete.layoutAt codeStart program
  no_overflow := by
    have all := widths program plain codeStart program.length
    rw [List.take_length] at all
    rw [Kraken.Program.size, all, ← whole_code, List.map_append, List.sum_append]
    have table : (([.byteArray ⟨Spec.Block.tagTableBytes.toArray⟩] : Program).map width).sum = 2048 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, ByteArray.size,
        List.size_toArray, Spec.Block.tagTableBytes_length, Nat.add_zero]
    rw [table, show (wholeCode.map width).sum = 1274 by decide +kernel]
    decide
  unique_labels := by decide +kernel

theorem tag_table : ((Kraken.Program.toExecutable program).addrOf 1366).toBitVec = 4491#64 := by
  have before := widths program plain codeStart 1366
  rw [Kraken.Executable.addrOf, Kraken.Program.sizeBefore_toExecutable, before]
  decide +kernel

def memory : List UInt8 :=
  spare ++ (retBytes ++ (context ++ (input ++ (output ++ (Spec.Block.tagTableBytes ++ guard)))))

def state : MachineData := { regs := { rsp := 4104, rdi := 4112 }, dmem := memory.At 4088#64 }

def frame : Mem 64 → Prop := Eq (guard.At 6539#64)

theorem receive_call :
    SysV.Call 16 (Eq (context.At 4112#64) ⋆ (Eq (input.At (qwordAt context 8)) ⋆
      (Eq (output.At (qwordAt context 10)) ⋆
        (Eq (Spec.Block.tagTableBytes.At ((Kraken.Program.toExecutable program).addrOf 1366).toBitVec) ⋆ frame))))
      32768 state := by
  rw [tag_table, show qwordAt context 8 = 4464#64 by decide +kernel,
    show qwordAt context 10 = 4476#64 by decide +kernel]
  have hs : spare.length = 16 := by decide
  have hr : retBytes.length = 8 := Int.toBytes_length 8 _
  have hC := context_length
  have hB : input.length = 12 := by decide
  have hO : output.length = 15 := by decide
  have hT := Spec.Block.tagTableBytes_length
  have hg : guard.length = 8 := by decide
  have hm : Eq (memory.At 4088#64) state.dmem := rfl
  unfold memory at hm
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_append, hs, hr, hC, hB, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hr, hC, hB, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hC, hB, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hB, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_append, hO, hT, hg]; omega),
    Mem.At_append_sep _ _ _ (by simp only [hT, hg]; omega)] at hm
  simp only [hs, hr, hC, hB, hO, hT, show 4088#64 + 16#64 = 4104#64 from rfl,
    show 4104#64 + 8#64 = 4112#64 from rfl, show 4112#64 + 352#64 = 4464#64 from rfl,
    show 4464#64 + 12#64 = 4476#64 from rfl, show 4476#64 + 15#64 = 4491#64 from rfl,
    show 4491#64 + 2048#64 = 6539#64 from rfl] at hm
  have hsp : state.regs.rsp.toBitVec = 4104#64 := by
    change (4104 : UInt64).toBitVec = 4104#64
    decide
  refine ⟨?_, rfl, ?_⟩
  · change (4104 : UInt64).toBitVec.toNat % 16 = 8
    decide
  · rw [hsp]
    have owned := Owned.intro hm hs
    rw [sep_comm_l (Owned 16 4088#64)] at owned
    exact owned

theorem argument : state.regs.rdi.toBitVec = 4112#64 := by
  change (4112 : UInt64).toBitVec = 4112#64
  decide

end SnappyAsm.X64.Receive.Concrete
