module

public import SnappyAsm.X64.Block.Length.Program
public import SnappyAsm.Spec.Block.TagTable

@[expose] public section
namespace SnappyAsm.X64.Block

open Kraken.X64

def symbol : String := "nyx_snappy_v1_decompress_block"
/-- The table of tag bytes, which follows the instructions. -/
def tagSymbol : String := "nyx_snappy_tag_table"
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
    (Length.results.take 5 ++ [jump "enter"] ++ Length.results.drop 6)

def setup : Program :=
  [mark "body", ins (.mov (.reg .rax) (.mem (at_ .rdi 104))),
   ins (.cmp (.reg .rax) (.reg .r10)), branch .c "capacity",
   ins (.mov (.reg .r8) (.mem (at_ .rdi 96))),
   ins (.mov (.reg .r9) (.reg .r8))]

def dispatch : Program :=
  [mark "slow", ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "end",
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
  [mark "finished", ins (.cmp (.reg .r10) (.imm (.int64 0))), branch .nz "rejected",
   ins (.mov (.reg .r10) (.reg .r8)), ins (.sub (.reg .r10) (.reg .r9)),
   ins (.mov (.reg .r11) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .rax) (.imm (.int64 0))), Length.jump "return",
   mark "rejected", ins (.mov (.reg .r10) (.reg .r8)),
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

/-- The callee-saved registers the fast path uses, and the vector registers that hold them. -/
def parked : List (Reg64 × RegMm) :=
  [(.rbx, .mm1), (.r12, .mm2), (.r13, .mm3), (.r14, .mm4), (.r15, .mm5)]

abbrev moveIn (r : RegMm) (a : Reg64) : Directive :=
  .instr (.avx .W64 .W128 (.movToAvx .W64 (.xmm r) (.reg (.low a .W64))))
abbrev moveOut (r : Reg64) (a : RegMm) : Directive :=
  .instr (.avx .W64 .W128 (.movFromAvx .W64 (.reg (.low r .W64)) (.xmm a)))

def park : Program :=
  [mark "enter"] ++ parked.map (fun (r, x) => moveIn x r) ++ [jump "body"]

def unpark : Program :=
  [mark "end"] ++ parked.map (fun (r, x) => moveOut r x) ++ [jump "finished", mark "malformed"] ++
    parked.map (fun (r, x) => moveOut r x) ++ [jump "rejected"]

abbrev sumOf (a b : Reg64) (disp : Int64) : AddrExpr :=
  ⟨some (.reg a), some ⟨b, .W8⟩, .int64 disp⟩

/-- Reads the tag at RSI through the table: R11 gets its length, RCX its offset (sixteen for a
short literal, zero for a tag this path does not take), RBX its kind, R12 the next tag after a
literal, R13 the next tag after a copy, and R14 the literal's bytes. -/
def fastParse : Program :=
  [mark "loop", ins (.mov (.reg .rax) (.reg .rdx)), ins (.sub (.reg .rax) (.reg .rsi)),
   ins (.cmp (.reg .rax) (.imm (.int64 80))), branch .c "slow",
   ins (.cmp (.reg .r10) (.imm (.int64 80))), branch .c "slow",
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.lea .r15 ⟨some .rip, none, .sub (.label tagSymbol) .after_current_instruction⟩),
   ins (.mov (.reg .r11) (.mem ⟨some (.reg .r15), some ⟨.rax, .W64⟩, .int64 0⟩)),
   mov32 .rcx (at_ .rsi 1),
   ins (.mov (.reg .rbx) (.reg .rax)), ins (.and (.reg .rbx) (.imm (.int64 3))),
   ins (.shr (.reg .rax) (.imm8 (.int64 2))),
   ins (.lea .r12 (sumOf .rsi .rax 2)), ins (.lea .r13 (sumOf .rsi .rbx 1)),
   ins (.lea .r14 (at_ .rsi 1)),
   ins (.mov (.reg .r15) (.reg .r11)), ins (.shr (.reg .r15) (.imm8 (.int64 32))),
   ins (.and (.reg .rcx) (.reg .r15)),
   ins (.mov (.reg .r15) (.reg .r11)), ins (.and (.reg .r15) (.imm (.int64 65535))),
   ins (.add (.reg .rcx) (.reg .r15)),
   ins (.shr (.reg .r11) (.imm8 (.int64 16))), ins (.and (.reg .r11) (.imm (.int64 255)))]

abbrev vectorIn (a : Reg64) (d : Int64) : Directive :=
  .instr (.avx .W64 .W128 (.movdqu (.avx (.xmm .mm0)) (.mem (at_ a d))))
abbrev vectorOut (a : Reg64) (d : Int64) : Directive :=
  .instr (.avx .W64 .W128 (.movdqu (.mem (at_ a d)) (.avx (.xmm .mm0))))

/-- Copies sixteen-byte chunks `first` to `first + count - 1` from `src` to the output. -/
def chunks (src : Reg64) (first count : Nat) : Program :=
  (List.range count).flatMap fun i =>
    [vectorIn src (.ofNat (16 * (first + i))), vectorOut .r8 (.ofNat (16 * (first + i)))]

/-- One short literal, or one copy at least sixteen bytes back, without a branch on which. The
bytes written past the tag stay inside the declared output. -/
def fastCopy : Program :=
  [ins (.cmp (.reg .rcx) (.imm (.int64 16))), branch .c "near",
   ins (.mov (.reg .r15) (.reg .r8)), ins (.sub (.reg .r15) (.reg .r9)),
   ins (.cmp (.reg .r15) (.reg .rcx)), branch .c "slow",
   ins (.mov (.reg .r15) (.reg .r8)), ins (.sub (.reg .r15) (.reg .rcx)),
   ins (.cmp (.reg .rbx) (.imm (.int64 0))),
   ins (.cmovcc .z .r15 (.reg .r14)), ins (.cmovcc .z .r13 (.reg .r12))] ++
  chunks .r15 0 2 ++
  [ins (.cmp (.reg .r11) (.imm (.int64 33))), branch .c "advance"] ++
  chunks .r15 2 2 ++
  [mark "advance", ins (.mov (.reg .rsi) (.reg .r13)), ins (.add (.reg .r8) (.reg .r11)),
   ins (.sub (.reg .r10) (.reg .r11)), jump "loop"]

/-- A copy one byte back repeats the last byte. -/
def fastRepeat : Program :=
  [mark "near", ins (.cmp (.reg .rcx) (.imm (.int64 1))), branch .nz "long",
   ins (.cmp (.reg .r8) (.reg .r9)), branch .z "slow",
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .r8 (-1)))),
   ins (.mov (.reg .rcx) (.imm (.int64 0x0101010101010101))),
   ins (.imul none (.reg .rax) (.reg .rcx)),
   moveIn .mm0 .rax,
   .instr (.avx .W64 .W128 (.punpckl .W64 (.avx (.xmm .mm0)) (.avx (.xmm .mm0)))),
   vectorOut .r8 0, vectorOut .r8 16, vectorOut .r8 32, vectorOut .r8 48, jump "advance"]

/-- A literal whose length takes one byte, up to 256 bytes. -/
def fastLong : Program :=
  [mark "long", ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.cmp (.reg .rax) (.imm (.int64 240))), branch .nz "slow",
   ins (.mov (.reg .rax) (.reg .rdx)), ins (.sub (.reg .rax) (.reg .rsi)),
   ins (.cmp (.reg .rax) (.imm (.int64 288))), branch .c "slow",
   ins (.cmp (.reg .r10) (.imm (.int64 288))), branch .c "slow",
   ins (.movzx (w' := .W8) (.reg .r11) (.mem (at_ .rsi 1))),
   ins (.inc (.reg .r11)), ins (.add (.reg .rsi) (.imm (.int64 2)))] ++
  chunks .rsi 0 8 ++
  [ins (.cmp (.reg .r11) (.imm (.int64 129))), branch .c "long_done"] ++
  chunks .rsi 8 8 ++
  [mark "long_done", ins (.add (.reg .rsi) (.reg .r11)), ins (.add (.reg .r8) (.reg .r11)),
   ins (.sub (.reg .r10) (.reg .r11)), jump "loop"]

/-- The instructions and labels, without the table. -/
def code : Program :=
  preamble ++ setup ++ dispatch ++ literalLength ++ literalCopy ++ copyFields ++
    shortCopy ++ backreferenceCopy ++ repeatCopy ++ finish ++ literalFinish ++ backrefFinish ++
    literalFinish2 ++ backrefFinish2 ++ literalOne ++ backrefOne ++
    park ++ unpark ++ fastParse ++ fastCopy ++ fastRepeat ++ fastLong ++ [.label tagSymbol]

def program : Program := code ++ [.byteArray ⟨SnappyAsm.Spec.Block.tagTableBytes.toArray⟩]

end SnappyAsm.X64.Block
