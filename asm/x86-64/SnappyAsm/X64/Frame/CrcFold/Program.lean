module

public import SnappyAsm.X64.Frame.Crc.Program

@[expose] public section
namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Crc (r32)

/-! # Masked CRC-32C by carry-less folding

Eight 16-byte lanes in XMM0-XMM7 each hold a polynomial. A step moves a lane 128 bytes forward by
multiplying its two quadwords by constants (XMM8) and adds the next input. The lanes are then
folded into one, that one is reduced to the 32-bit register of the table program, and the table
program finishes the last bytes, at most 127. With `copy` the same loads also go to an output.

The program uses PCLMULQDQ; the caller must have checked the CPU for it. -/

def symbol : Bool → String
  | false => "nyx_snappy_v1_masked_crc32c_clmul"
  | true => "nyx_snappy_v1_copy_crc32c_clmul"

abbrev sse (op : AvxOperation .W128) : Directive := .instr (.avx .W64 .W128 op)
abbrev xmm (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)

def laneReg : Nat → RegMm
  | 0 => .mm0 | 1 => .mm1 | 2 => .mm2 | 3 => .mm3 | 4 => .mm4 | 5 => .mm5 | 6 => .mm6 | _ => .mm7

/-- `XMM8 := high ++ low`, through RAX and XMM9. -/
def constants (low high : Int64) : Program :=
  [ins (.mov (.reg .rax) (.imm (.int64 low))), sse (.movToAvx .W64 (.xmm .mm8) (.reg .rax)),
   ins (.mov (.reg .rax) (.imm (.int64 high))), sse (.movToAvx .W64 (.xmm .mm9) (.reg .rax)),
   sse (.punpckl .W64 (xmm .mm8) (xmm .mm9))]

/-- `r := r.low * XMM8.low + r.high * XMM8.high`, through XMM9. -/
def foldCode (r : RegMm) : Program :=
  [sse (.movdqa (xmm .mm9) (xmm r)), sse (.pclmulqdq (xmm r) (xmm .mm8) (.int64 0x00)),
   sse (.pclmulqdq (xmm .mm9) (xmm .mm8) (.int64 0x11)), sse (.pxor (xmm r) (xmm .mm9))]

/-- XMM9 := the next lane of input, also written to the output when copying. -/
def nextCode (copy : Bool) (lane : Nat) : Program :=
  sse (.movdqu (xmm .mm9) (.mem (at_ .rsi (.ofNat (16 * lane))))) ::
  if copy then [sse (.movdqu (.mem (at_ .rdx (.ofNat (16 * lane)))) (xmm .mm9))] else []

def startLane (copy : Bool) (lane : Nat) : Program :=
  nextCode copy lane ++ [sse (.movdqa (xmm (laneReg lane)) (xmm .mm9))]

def stepLane (copy : Bool) (lane : Nat) : Program :=
  foldCode (laneReg lane) ++ nextCode copy lane ++ [sse (.pxor (xmm (laneReg lane)) (xmm .mm9))]

def advance (copy : Bool) : Program :=
  [ins (.add (.reg .rsi) (.imm (.int64 128)))] ++
  (if copy then [ins (.add (.reg .rdx) (.imm (.int64 128)))] else []) ++
  [ins (.sub (.reg .r11) (.imm (.int64 128))), ins (.cmp (.reg .r11) (.imm (.int64 128)))]

def joinLane (lane : Nat) : Program :=
  foldCode .mm0 ++ [sse (.pxor (xmm .mm0) (xmm (laneReg lane)))]

/-- R10 := the table register after XMM0's 16 bytes: two folds to 64 bits, then a Barrett
reduction with the quotient constant in XMM8's low half and the polynomial in its high half. -/
def reduceCode : Program :=
  constants 0x493c7d2700000000 0x100000000 ++ foldCode .mm0 ++
  [ins (.mov (.reg .rax) (.imm (.int64 (-0x22ba554800000000)))),
   sse (.movToAvx .W64 (.xmm .mm8) (.reg .rax)),
   sse (.movdqa (xmm .mm9) (xmm .mm0)), sse (.pclmulqdq (xmm .mm9) (xmm .mm8) (.int64 0x00)),
   sse (.pxor (xmm .mm9) (xmm .mm0)), sse (.punpckh .W64 (xmm .mm9) (xmm .mm9)),
   sse (.movFromAvx .W64 (.reg .r10) (.xmm .mm9))] ++
  constants 0xdea713f1 0x105ec76f1 ++
  [sse (.movToAvx .W32 (.xmm .mm9) (.reg (r32 .r10))),
   sse (.pclmulqdq (xmm .mm9) (xmm .mm8) (.int64 0x00)),
   sse (.movFromAvx .W32 (.reg (r32 .rax)) (.xmm .mm9)),
   sse (.movToAvx .W32 (.xmm .mm9) (.reg (r32 .rax))),
   sse (.pclmulqdq (xmm .mm9) (xmm .mm8) (.int64 0x10)),
   sse (.movFromAvx .W64 (.reg .rax) (.xmm .mm9)),
   ins (.xor (.reg .r10) (.reg .rax)), ins (.shr (.reg .r10) (.imm8 (.int64 32)))]

/-- Copies the last R11 bytes, at most 127, through R9 and RCX; RSI and R11 stay. -/
def copyTail : Program :=
  [ins (.mov (.reg .r9) (.reg .rsi)), ins (.mov (.reg .rcx) (.reg .r11)),
   .label ".Lsnappy_copy_vectors",
   ins (.cmp (.reg .rcx) (.imm (.int64 16))), ins (.jcc .c ".Lsnappy_copy_bytes"),
   sse (.movdqu (xmm .mm9) (.mem (at_ .r9 0))), sse (.movdqu (.mem (at_ .rdx 0)) (xmm .mm9)),
   ins (.add (.reg .r9) (.imm (.int64 16))), ins (.add (.reg .rdx) (.imm (.int64 16))),
   ins (.sub (.reg .rcx) (.imm (.int64 16))),
   ins (.jmp (.rel (.sub (.label ".Lsnappy_copy_vectors") .after_current_instruction))),
   .label ".Lsnappy_copy_bytes",
   ins (.test (.reg .rcx) (.reg .rcx)), ins (.jcc .z ".Lsnappy_copy_done"),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .r9 0))),
   .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 0)) (.reg .al))),
   ins (.inc (.reg .r9)), ins (.inc (.reg .rdx)), ins (.dec (.reg .rcx)),
   ins (.jmp (.rel (.sub (.label ".Lsnappy_copy_bytes") .after_current_instruction))),
   .label ".Lsnappy_copy_done"]

def head (copy : Bool) : Program :=
  [.label (symbol copy),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))), ins (.mov (.reg .r11) (.mem (at_ .rdi 88)))] ++
  (if copy then [ins (.mov (.reg .rdx) (.mem (at_ .rdi 96)))] else []) ++
  [ins (.mov (.reg .r10) (.imm (.int64 0xffffffff))),
   ins (.cmp (.reg .r11) (.imm (.int64 128))), ins (.jcc .c ".Lsnappy_fold_done")]

def lanes (f : Nat → Program) (from_ count : Nat) : Program :=
  ((List.range' from_ count).map f).flatten

def foldProgram (copy : Bool) : Program :=
  head copy ++ constants 0x6577b24500000000 0x7417153f00000000 ++ lanes (startLane copy) 0 8 ++
  [sse (.movToAvx .W64 (.xmm .mm9) (.reg .r10)), sse (.pxor (xmm .mm0) (xmm .mm9))] ++
  advance copy ++ [ins (.jcc .c ".Lsnappy_fold_join"), .label ".Lsnappy_fold"] ++
  lanes (stepLane copy) 0 8 ++ advance copy ++
  [ins (.jcc .nc ".Lsnappy_fold"), .label ".Lsnappy_fold_join"] ++
  constants 0x3743f7bd00000000 0x3171d43000000000 ++ lanes joinLane 1 7 ++ reduceCode ++
  [.label ".Lsnappy_fold_done"] ++ if copy then copyTail else []

abbrev tablePart : Program := Crc.tableProgram

def program (copy : Bool) : Program := foldProgram copy ++ tablePart

end SnappyAsm.X64.Frame.CrcFold
