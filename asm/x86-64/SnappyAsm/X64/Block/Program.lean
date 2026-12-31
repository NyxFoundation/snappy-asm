module

public import SnappyAsm.X64.Block.Length.Program

@[expose] public section
namespace SnappyAsm.X64.Block

open Kraken.X64

def symbol : String := "nyx_snappy_v1_decompress_block"
def label (name : String) : String := ".Lsnappy_block_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))
abbrev mov32 (r : Reg64) (address : AddrExpr) : Directive :=
  .instr (.regular .W64 .W32 (.mov (.reg (.low r .W32)) (.mem address)))
abbrev storeByte : Directive :=
  .instr (.regular .W64 .W8 (.mov (.mem (at_ .r8 0)) (.reg .al)))

/-- The standalone length entry's exact core; only its successful jump changes.
The error exit retains the original zero-length result and common return. -/
def preamble : Program :=
  [.label symbol] ++ Length.initialization.drop 1 ++ Length.varint ++
    (Length.results.take 5 ++ [jump "body"] ++ Length.results.drop 6)

def setup : Program :=
  [mark "body", ins (.mov (.reg .rax) (.mem (at_ .rdi 104))),
   ins (.cmp (.reg .rax) (.reg .r10)), branch .c "capacity",
   ins (.mov (.reg .r8) (.mem (at_ .rdi 96))),
   ins (.mov (.reg .r9) (.reg .r8))]

def dispatch : Program :=
  [mark "loop", ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "end",
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.inc (.reg .rsi)), ins (.mov (.reg .r11) (.reg .rax)),
   ins (.shr (.reg .r11) (.imm8 (.int64 2))),
   ins (.and (.reg .rax) (.imm (.int64 3))),
   ins (.cmp (.reg .rax) (.imm (.int64 0))), branch .z "literal",
   ins (.cmp (.reg .rax) (.imm (.int64 1))), branch .z "copy1",
   ins (.cmp (.reg .rax) (.imm (.int64 2))), branch .z "copy2", jump "copy4"]

def literalLength : Program :=
  [mark "literal", ins (.cmp (.reg .r11) (.imm (.int64 60))), branch .c "literal_ready",
   ins (.sub (.reg .r11) (.imm (.int64 59))),
   ins (.mov (.reg .rax) (.reg .rdx)), ins (.sub (.reg .rax) (.reg .rsi)),
   ins (.cmp (.reg .rax) (.reg .r11)), branch .c "malformed",
   ins (.cmp (.reg .r11) (.imm (.int64 1))), branch .z "literal1",
   ins (.cmp (.reg .r11) (.imm (.int64 2))), branch .z "literal2",
   ins (.cmp (.reg .r11) (.imm (.int64 3))), branch .z "literal3",
   mov32 .r11 (at_ .rsi 0), ins (.add (.reg .rsi) (.imm (.int64 4))), jump "literal_ready",
   mark "literal1", ins (.movzx (w' := .W8) (.reg .r11) (.mem (at_ .rsi 0))),
   ins (.inc (.reg .rsi)), jump "literal_ready",
   mark "literal2", ins (.movzx (w' := .W16) (.reg .r11) (.mem (at_ .rsi 0))),
   ins (.add (.reg .rsi) (.imm (.int64 2))), jump "literal_ready",
   mark "literal3", ins (.movzx (w' := .W16) (.reg .r11) (.mem (at_ .rsi 0))),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 2))),
   ins (.shl (.reg .rax) (.imm8 (.int64 16))), ins (.or (.reg .r11) (.reg .rax)),
   ins (.add (.reg .rsi) (.imm (.int64 3))),
   mark "literal_ready", ins (.inc (.reg .r11)),
   ins (.cmp (.reg .r10) (.reg .r11)), branch .c "malformed",
   ins (.mov (.reg .rax) (.reg .rdx)), ins (.sub (.reg .rax) (.reg .rsi)),
   ins (.cmp (.reg .rax) (.reg .r11)), branch .c "malformed",
   ins (.sub (.reg .r10) (.reg .r11))]

def literalWords (words : Nat) : Program :=
  (List.range words).flatMap fun i =>
    [ins (.mov (.reg .rax) (.mem (at_ .rsi (.ofNat (8 * i))))),
     ins (.mov (.mem (at_ .r8 (.ofNat (8 * i)))) (.reg .rax))]

/-- Baseline SSE2 unaligned moves; no AVX, dispatch, or alignment assumption. -/
def literalVectors (words : Nat) : Program :=
  (List.range words).flatMap fun i =>
    [.instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm0)) (.mem (at_ .rsi (.ofNat (16 * i)))))),
     .instr (.avx .W64 .W128 (.movdqu (.mem (at_ .r8 (.ofNat (16 * i)))) (.avx (.xmm .mm0))))]

def literalCopy : Program :=
  [mark "literal128", ins (.cmp (.reg .r11) (.imm (.int64 128))), branch .c "literal8"] ++
  literalVectors 8 ++
  [ins (.add (.reg .rsi) (.imm (.int64 128))), ins (.add (.reg .r8) (.imm (.int64 128))),
   ins (.sub (.reg .r11) (.imm (.int64 128))), jump "literal128",
   mark "literal8", ins (.cmp (.reg .r11) (.imm (.int64 16))), branch .c "literal_finish"] ++
  literalWords 1 ++
  [ins (.add (.reg .rsi) (.imm (.int64 8))), ins (.add (.reg .r8) (.imm (.int64 8))),
   ins (.sub (.reg .r11) (.imm (.int64 8))), jump "literal8",
   mark "literal_tail", ins (.cmp (.reg .r11) (.imm (.int64 0))), branch .z "loop",
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))), storeByte,
   ins (.inc (.reg .rsi)), ins (.inc (.reg .r8)), ins (.dec (.reg .r11)), jump "literal_tail"]

def copyFields : Program :=
  [mark "copy1", ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "malformed",
   ins (.mov (.reg .rcx) (.reg .r11)), ins (.shr (.reg .rcx) (.imm8 (.int64 3))),
   ins (.shl (.reg .rcx) (.imm8 (.int64 8))),
   ins (.and (.reg .r11) (.imm (.int64 7))), ins (.add (.reg .r11) (.imm (.int64 4))),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.or (.reg .rcx) (.reg .rax)), ins (.inc (.reg .rsi)), jump "copy_ready",
   mark "copy2", ins (.mov (.reg .rax) (.reg .rdx)), ins (.sub (.reg .rax) (.reg .rsi)),
   ins (.cmp (.reg .rax) (.imm (.int64 2))), branch .c "malformed",
   ins (.movzx (w' := .W16) (.reg .rcx) (.mem (at_ .rsi 0))),
   ins (.add (.reg .rsi) (.imm (.int64 2))), ins (.inc (.reg .r11)), jump "copy_ready",
   mark "copy4", ins (.mov (.reg .rax) (.reg .rdx)), ins (.sub (.reg .rax) (.reg .rsi)),
   ins (.cmp (.reg .rax) (.imm (.int64 4))), branch .c "malformed",
   mov32 .rcx (at_ .rsi 0), ins (.add (.reg .rsi) (.imm (.int64 4))), ins (.inc (.reg .r11)),
   mark "copy_ready", ins (.cmp (.reg .rcx) (.imm (.int64 0))), branch .z "malformed",
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .r9)),
   ins (.cmp (.reg .rax) (.reg .rcx)), branch .c "malformed",
   ins (.cmp (.reg .r10) (.reg .r11)), branch .c "malformed",
   ins (.sub (.reg .r10) (.reg .r11)),
   ins (.cmp (.reg .rcx) (.imm (.int64 1))), branch .z "repeat",
   ins (.cmp (.reg .rcx) (.imm (.int64 8))), branch .c "copy_small", jump "copy8"]

/-- Produce eight bytes sequentially before replacing a short period by its
smallest multiple at least eight. Every byte is inside this validated tag. -/
def shortCopy : Program :=
  [mark "copy_small", ins (.cmp (.reg .r11) (.imm (.int64 8))), branch .c "copy_tail"] ++
  (List.replicate 8
    [ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
     ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rax 0))), storeByte,
     ins (.inc (.reg .r8))]).flatten ++
  [ins (.sub (.reg .r11) (.imm (.int64 8))), ins (.mov (.reg .rax) (.reg .rcx)),
   mark "copy_period", ins (.add (.reg .rcx) (.reg .rax)),
   ins (.cmp (.reg .rcx) (.imm (.int64 8))), branch .c "copy_period"]

def backreferenceCopy : Program :=
  [mark "copy8", ins (.cmp (.reg .r11) (.imm (.int64 16))), branch .c "copy_finish",
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.mov (.reg .rax) (.mem (at_ .rax 0))),
   ins (.mov (.mem (at_ .r8 0)) (.reg .rax)),
   ins (.add (.reg .r8) (.imm (.int64 8))), ins (.sub (.reg .r11) (.imm (.int64 8))),
   jump "copy8", mark "copy_tail",
   ins (.cmp (.reg .r11) (.imm (.int64 0))), branch .z "loop",
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rax 0))), storeByte,
   ins (.inc (.reg .r8)), ins (.dec (.reg .r11)), jump "copy_tail"]

def repeatCopy : Program :=
  [mark "repeat", ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .r8 (-1)))),
   ins (.mov (.reg .rcx) (.reg .rax)), ins (.shl (.reg .rcx) (.imm8 (.int64 8))),
   ins (.or (.reg .rax) (.reg .rcx)), ins (.mov (.reg .rcx) (.reg .rax)),
   ins (.shl (.reg .rcx) (.imm8 (.int64 16))), ins (.or (.reg .rax) (.reg .rcx)),
   ins (.mov (.reg .rcx) (.reg .rax)), ins (.shl (.reg .rcx) (.imm8 (.int64 32))),
   ins (.or (.reg .rax) (.reg .rcx)),
   mark "repeat8", ins (.cmp (.reg .r11) (.imm (.int64 8))), branch .c "repeat_tail",
   ins (.mov (.mem (at_ .r8 0)) (.reg .rax)),
   ins (.add (.reg .r8) (.imm (.int64 8))), ins (.sub (.reg .r11) (.imm (.int64 8))),
   jump "repeat8", mark "repeat_tail",
   ins (.cmp (.reg .r11) (.imm (.int64 0))), branch .z "loop", storeByte,
   ins (.inc (.reg .r8)), ins (.dec (.reg .r11)), jump "repeat_tail"]

def finish : Program :=
  [mark "end", ins (.cmp (.reg .r10) (.imm (.int64 0))), branch .nz "malformed",
   ins (.mov (.reg .r10) (.reg .r8)), ins (.sub (.reg .r10) (.reg .r9)),
   ins (.mov (.reg .r11) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .rax) (.imm (.int64 0))), Length.jump "return",
   mark "malformed", ins (.mov (.reg .r10) (.reg .r8)),
   ins (.sub (.reg .r10) (.reg .r9)), ins (.mov (.reg .r11) (.imm (.int64 0))),
   ins (.mov (.reg .rax) (.imm (.int64 1))), Length.jump "return",
   mark "capacity", ins (.mov (.reg .r10) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.imm (.int64 0))),
   ins (.mov (.reg .rax) (.imm (.int64 2))), Length.jump "return"]

/-- The first and last words cover a short tail without touching another tag.
The cursor advances by the exact remaining count before the final store. -/
def literalFinish : Program :=
  [mark "literal_finish", ins (.cmp (.reg .r11) (.imm (.int64 8))), branch .c "literal_finish4",
   ins (.mov (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.mov (.mem (at_ .r8 0)) (.reg .rax)),
   ins (.add (.reg .rsi) (.reg .r11)), ins (.add (.reg .r8) (.reg .r11)),
   ins (.mov (.reg .rax) (.mem (at_ .rsi (-8)))),
   ins (.mov (.mem (at_ .r8 (-8))) (.reg .rax)),
   ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop",
   mark "literal_finish4", ins (.cmp (.reg .r11) (.imm (.int64 4))), branch .c "literal_finish2",
   mov32 .rax (at_ .rsi 0),
   .instr (.regular .W64 .W32 (.mov (.mem (at_ .r8 0)) (.reg (.low .rax .W32)))),
   ins (.add (.reg .rsi) (.reg .r11)), ins (.add (.reg .r8) (.reg .r11)),
   mov32 .rax (at_ .rsi (-4)),
   .instr (.regular .W64 .W32 (.mov (.mem (at_ .r8 (-4))) (.reg (.low .rax .W32)))),
   ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop"]

/-- The eight-byte minimum offset keeps both reads inside the already produced
prefix, including when the two destination words overlap. -/
def backrefFinish : Program :=
  [mark "copy_finish", ins (.cmp (.reg .r11) (.imm (.int64 8))), branch .c "copy_finish4",
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.mov (.reg .rax) (.mem (at_ .rax 0))),
   ins (.mov (.mem (at_ .r8 0)) (.reg .rax)),
   ins (.add (.reg .r8) (.reg .r11)),
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.mov (.reg .rax) (.mem (at_ .rax (-8)))),
   ins (.mov (.mem (at_ .r8 (-8))) (.reg .rax)),
   ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop",
   mark "copy_finish4", ins (.cmp (.reg .r11) (.imm (.int64 4))), branch .c "copy_finish2",
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   mov32 .rax (at_ .rax 0),
   .instr (.regular .W64 .W32 (.mov (.mem (at_ .r8 0)) (.reg (.low .rax .W32)))),
   ins (.add (.reg .r8) (.reg .r11)),
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   mov32 .rax (at_ .rax (-4)),
   .instr (.regular .W64 .W32 (.mov (.mem (at_ .r8 (-4))) (.reg (.low .rax .W32)))),
   ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop"]

def literalFinish2 : Program :=
  [mark "literal_finish2", ins (.cmp (.reg .r11) (.imm (.int64 2))), branch .c "literal_one",
   ins (.movzx (w' := .W16) (.reg .rax) (.mem (at_ .rsi 0))),
   .instr (.regular .W64 .W16 (.mov (.mem (at_ .r8 0)) (.reg (.low .rax .W16)))),
   ins (.add (.reg .rsi) (.reg .r11)), ins (.add (.reg .r8) (.reg .r11)),
   ins (.movzx (w' := .W16) (.reg .rax) (.mem (at_ .rsi (-2)))),
   .instr (.regular .W64 .W16 (.mov (.mem (at_ .r8 (-2))) (.reg (.low .rax .W16)))),
   ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop"]

def backrefFinish2 : Program :=
  [mark "copy_finish2", ins (.cmp (.reg .r11) (.imm (.int64 2))), branch .c "copy_one",
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.movzx (w' := .W16) (.reg .rax) (.mem (at_ .rax 0))),
   .instr (.regular .W64 .W16 (.mov (.mem (at_ .r8 0)) (.reg (.low .rax .W16)))),
   ins (.add (.reg .r8) (.reg .r11)),
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.movzx (w' := .W16) (.reg .rax) (.mem (at_ .rax (-2)))),
   .instr (.regular .W64 .W16 (.mov (.mem (at_ .r8 (-2))) (.reg (.low .rax .W16)))),
   ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop"]

/-- Zero or one remaining byte finishes directly instead of re-entering a loop. -/
def literalOne : Program :=
  [mark "literal_one", ins (.cmp (.reg .r11) (.imm (.int64 0))), branch .z "loop",
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))), storeByte,
   ins (.inc (.reg .rsi)), ins (.inc (.reg .r8)),
   ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop"]

def backrefOne : Program :=
  [mark "copy_one", ins (.cmp (.reg .r11) (.imm (.int64 0))), branch .z "loop",
   ins (.mov (.reg .rax) (.reg .r8)), ins (.sub (.reg .rax) (.reg .rcx)),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rax 0))), storeByte,
   ins (.inc (.reg .r8)), ins (.mov (.reg .r11) (.imm (.int64 0))), jump "loop"]

def program : Program :=
  preamble ++ setup ++ dispatch ++ literalLength ++ literalCopy ++ copyFields ++
    shortCopy ++ backreferenceCopy ++ repeatCopy ++ finish ++ literalFinish ++ backrefFinish ++
    literalFinish2 ++ backrefFinish2 ++ literalOne ++ backrefOne

end SnappyAsm.X64.Block
