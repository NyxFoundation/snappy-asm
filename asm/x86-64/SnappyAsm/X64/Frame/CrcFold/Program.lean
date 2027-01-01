module

public import SnappyAsm.X64.Frame.Crc.Program

@[expose] public section
namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Crc (r32)

/-! # Masked CRC-32C by carry-less folding

Eight 16-byte lanes in XMM0-XMM7 each hold a polynomial. A step moves a lane 128 bytes forward by
multiplying its two quadwords by constants (XMM8) and adds the next input. The lanes are then
folded into one, which goes on alone over the remaining whole lanes and is reduced to the 32-bit
register. The last 0-15 bytes are one quadword and one shorter piece, each reduced like the lane
before them. There is no table. With `copy` the same loads also go to an output.

The program uses PCLMULQDQ; the caller must have checked the CPU for it. -/

def symbol : Bool → String
  | false => "nyx_snappy_v1_masked_crc32c_clmul"
  | true => "nyx_snappy_v1_copy_crc32c_clmul"

/-- Labels differ between the two programs, so that both fit into one larger program. -/
def label (copy : Bool) (name : String) : String :=
  (if copy then ".Lsnappy_copy_" else ".Lsnappy_fold_") ++ name

abbrev mark (copy : Bool) (name : String) : Directive := .label (label copy name)
abbrev jump (copy : Bool) (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label copy name)) .after_current_instruction)))
abbrev branch (copy : Bool) (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label copy name))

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

/-- The pointers go `n` bytes forward, and the count of what is left goes down. -/
def skip (copy : Bool) (n : Int64) : Program :=
  ins (.add (.reg .rsi) (.imm (.int64 n))) ::
  (if copy then [ins (.add (.reg .rdx) (.imm (.int64 n)))] else []) ++
  [ins (.sub (.reg .r11) (.imm (.int64 n)))]

def advance (copy : Bool) : Program :=
  skip copy 128 ++ [ins (.cmp (.reg .r11) (.imm (.int64 128)))]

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

/-- R10 := the table register after the quadword in `r`: a lane whose first half is zero. -/
def quadCode (r : Reg64) : Program :=
  [sse (.movToAvx .W64 (.xmm .mm9) (.reg (.low r .W64))), sse (.pxor (xmm .mm0) (xmm .mm0)),
   sse (.punpckl .W64 (xmm .mm0) (xmm .mm9))] ++ reduceCode

/-- The register joins the first lane. -/
def seedCode : Program :=
  [sse (.movToAvx .W64 (.xmm .mm9) (.reg .r10)), sse (.pxor (xmm .mm0) (xmm .mm9))]

/-- Whole lanes after the first, one at a time, and then the reduction. -/
def singleCode (copy : Bool) : Program :=
  [mark copy "single",
   ins (.cmp (.reg .r11) (.imm (.int64 16))), branch copy .c "reduce"] ++
  stepLane copy 0 ++ skip copy 16 ++
  [jump copy "single",
   mark copy "reduce"] ++ reduceCode

def storeWord (copy : Bool) (d : Int64) (r : Reg64) : Program :=
  if copy then [ins (.mov (.mem (at_ .rdx d)) (.reg (.low r .W64)))] else []

/-- A quadword, if that much is left. -/
def wordCode (copy : Bool) : Program :=
  [mark copy "word",
   ins (.cmp (.reg .r11) (.imm (.int64 8))), branch copy .c "part",
   ins (.mov (.reg .rax) (.mem (at_ .rsi 0)))] ++ storeWord copy 0 .rax ++
  [ins (.xor (.reg .r10) (.reg .rax))] ++ quadCode .r10 ++ skip copy 8

/-- The last 1-7 bytes come in R9, from the last quadword of the input or, when the input is
shorter than that, one by one from its end. RCX holds the bits of a quadword they leave free, and
R8 what the register keeps of itself. -/
def partCode (copy : Bool) : Program :=
  [mark copy "part",
   ins (.test (.reg .r11) (.reg .r11)), branch copy .z "finish",
   ins (.mov (.reg .rcx) (.reg .r11)), ins (.shl (.reg .rcx) (.imm8 (.int64 3))),
   ins (.mov (.reg .r8) (.reg .r10)), ins (.shr (.reg .r8) .cl), ins (.neg (.reg .rcx)),
   ins (.add (.reg .rsi) (.reg .r11))] ++
  (if copy then [ins (.add (.reg .rdx) (.reg .r11))] else []) ++
  [ins (.cmp (.mem (at_ .rdi 88)) (.imm (.int64 8))), branch copy .c "bytes",
   ins (.mov (.reg .r9) (.mem (at_ .rsi (-8))))] ++ storeWord copy (-8) .r9 ++
  [ins (.shr (.reg .r9) .cl),
   jump copy "last",
   mark copy "bytes", ins (.mov (.reg .r9) (.imm (.int64 0))),
   mark copy "byte", ins (.shl (.reg .r9) (.imm8 (.int64 8))),
   ins (.dec (.reg .rsi)), ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0)))] ++
  (if copy then [ins (.dec (.reg .rdx)),
    .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 0)) (.reg .al)))] else []) ++
  [ins (.or (.reg .r9) (.reg .rax)), ins (.dec (.reg .r11)), branch copy .nz "byte",
   mark copy "last",
   ins (.xor (.reg .r9) (.reg .r10)), ins (.shl (.reg .r9) .cl)] ++ quadCode .r9 ++
  [ins (.xor (.reg .r10) (.reg .r8))]

def head (copy : Bool) : Program :=
  [.label (symbol copy),
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))), ins (.mov (.reg .r11) (.mem (at_ .rdi 88)))] ++
  (if copy then [ins (.mov (.reg .rdx) (.mem (at_ .rdi 96)))] else []) ++
  [ins (.mov (.reg .r10) (.imm (.int64 0xffffffff))),
   ins (.cmp (.reg .r11) (.imm (.int64 128))), branch copy .c "short"]

def lanes (f : Nat → Program) (from_ count : Nat) : Program :=
  ((List.range' from_ count).map f).flatten

/-- 128 bytes and more, until one lane is left. -/
def wideCode (copy : Bool) : Program :=
  constants 0x6577b24500000000 0x7417153f00000000 ++ lanes (startLane copy) 0 8 ++ seedCode ++
  advance copy ++ [branch copy .c "join", mark copy "loop"] ++
  lanes (stepLane copy) 0 8 ++ advance copy ++
  [branch copy .nc "loop", mark copy "join"] ++
  constants 0x3743f7bd00000000 0x3171d43000000000 ++ lanes joinLane 1 7 ++
  [jump copy "single"]

/-- The first lane of 16 to 127 bytes. -/
def shortCode (copy : Bool) : Program :=
  [mark copy "short",
   ins (.cmp (.reg .r11) (.imm (.int64 16))), branch copy .c "word"] ++
  constants 0x3743f7bd00000000 0x3171d43000000000 ++ startLane copy 0 ++ seedCode ++ skip copy 16

def program (copy : Bool) : Program :=
  head copy ++ wideCode copy ++ shortCode copy ++ singleCode copy ++ wordCode copy ++
  partCode copy ++ mark copy "finish" :: Crc.publishCode

end SnappyAsm.X64.Frame.CrcFold
