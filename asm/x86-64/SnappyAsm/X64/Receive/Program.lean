module

public import SnappyAsm.X64.Block.Program
public import SnappyAsm.X64.Frame.CrcFold.Program

@[expose] public section
namespace SnappyAsm.X64.Receive

open Kraken.X64
open Frame

/-! # One step of receiving a message

The context has 44 words. Words 0-7 live from step to step: phase, cap, declared length, index of
the length byte, verified output, frame bytes so far, kind of the frame, and the bytes needed next.
Words 8-11 are this call's input, its size, the output and its capacity. Words 12-43 are the
context of the decoder and the checksums, which are part of this program and are called.

RBX holds the context across those calls and is the one register pushed. -/

def symbol : String := "nyx_snappy_v1_receive_step"
def label (name : String) : String := ".Lsnappy_receive_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))
abbrev call (name : String) : Directive :=
  ins (.call (.rel (.sub (.label name) .after_current_instruction)))

abbrev load (r : Reg64) (d : Int64) : Directive := ins (.mov (.reg (.low r .W64)) (.mem (at_ .rbx d)))
abbrev store (d : Int64) (r : Reg64) : Directive := ins (.mov (.mem (at_ .rbx d)) (.reg (.low r .W64)))
abbrev const (r : Reg64) (v : Int64) : Directive := ins (.mov (.reg (.low r .W64)) (.imm (.int64 v)))
abbrev load32 (r : Reg64) (a : Reg64) (d : Int64) : Directive :=
  .instr (.regular .W64 .W32 (.mov (.reg (.low r .W32)) (.mem (at_ a d))))

/-- The state to continue with, the bytes needed for it, and the result `NEED_INPUT`. -/
def want (phase need : Int64) : Program :=
  [const .rcx phase, store 0 .rcx, const .rcx need, store 56 .rcx, const .rax 1, jump "return"]

def entry : Program :=
  [.label symbol, ins (.push (.reg .rbx)), ins (.mov (.reg .rbx) (.reg .rdi)),
   load .rax 0, load .rsi 64,
   ins (.cmp (.reg .rax) (.imm (.int64 1))), branch .z "header", branch .nc "body"]

/-- One byte of the length. -/
def lengthCode : Program :=
  [ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))), load .r8 24,
   ins (.cmp (.reg .r8) (.imm (.int64 9))), branch .nz "digit",
   ins (.cmp (.reg .rax) (.imm (.int64 2))), branch .nc "rejected",
   mark "digit",
   ins (.mov (.reg .rcx) (.reg .r8)), ins (.shl (.reg .rcx) (.imm8 (.int64 3))),
   ins (.sub (.reg .rcx) (.reg .r8)),
   ins (.mov (.reg .rdx) (.reg .rax)), ins (.and (.reg .rdx) (.imm (.int64 127))),
   ins (.shl (.reg .rdx) .cl), load .rcx 16, ins (.add (.reg .rdx) (.reg .rcx)), store 16 .rdx,
   ins (.cmp (.reg .rax) (.imm (.int64 128))), branch .nc "digits",
   load .rcx 8, ins (.cmp (.reg .rcx) (.reg .rdx)), branch .c "rejected"] ++
  want 1 4 ++
  [mark "digits", ins (.inc (.reg .r8)), store 24 .r8] ++ want 0 1

/-- Four bytes: the kind of a frame and the size of its body. -/
def headerCode : Program :=
  [mark "header",
   load32 .rax .rsi 0,
   ins (.movzx (w' := .W8) (.reg .rcx) (.reg .al)),
   ins (.mov (.reg .rdx) (.reg .rax)), ins (.shr (.reg .rdx) (.imm8 (.int64 8))),
   load .r8 40, ins (.test (.reg .r8) (.reg .r8)), branch .nz "sized",
   ins (.cmp (.reg .rcx) (.imm (.int64 255))), branch .nz "rejected",
   mark "sized",
   ins (.cmp (.reg .rdx) (.imm (.int64 76491))), branch .nc "rejected",
   ins (.add (.reg .r8) (.imm (.int64 4))), ins (.add (.reg .r8) (.reg .rdx)),
   -- More than the declared length and 1,024 bytes: the excess may be a sixth of it.
   load .r9 16, ins (.mov (.reg .r10) (.reg .r8)),
   ins (.mov (.reg .r11) (.reg .r9)), ins (.add (.reg .r11) (.imm (.int64 1024))),
   ins (.sub (.reg .r10) (.reg .r11)), branch .c "within",
   ins (.mov (.reg .r11) (.reg .r10)), ins (.add (.reg .r11) (.reg .r11)),
   ins (.add (.reg .r11) (.reg .r10)), ins (.add (.reg .r11) (.reg .r11)),
   ins (.cmp (.reg .r9) (.reg .r11)), branch .c "rejected",
   mark "within",
   ins (.cmp (.reg .rcx) (.imm (.int64 2))), branch .nc "other",
   ins (.cmp (.reg .rdx) (.imm (.int64 4))), branch .c "rejected", jump "accepted",
   mark "other",
   ins (.cmp (.reg .rcx) (.imm (.int64 128))), branch .c "rejected",
   ins (.cmp (.reg .rcx) (.imm (.int64 255))), branch .nz "accepted",
   ins (.cmp (.reg .rdx) (.imm (.int64 6))), branch .nz "rejected",
   mark "accepted",
   store 40 .r8, store 48 .rcx,
   ins (.test (.reg .rdx) (.reg .rdx)), branch .z "next",
   const .rcx 2, store 0 .rcx, store 56 .rdx, const .rax 1, jump "return"]

/-- A body: first the frames without data. -/
def bodyCode : Program :=
  [mark "body", load .rcx 48,
   ins (.cmp (.reg .rcx) (.imm (.int64 2))), branch .c "data",
   ins (.cmp (.reg .rcx) (.imm (.int64 255))), branch .nz "next",
   load32 .rax .rsi 0, ins (.cmp (.reg .rax) (.imm (.int64 0x50614e73))), branch .nz "rejected",
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 4))),
   ins (.cmp (.reg .rax) (.imm (.int64 0x70))), branch .nz "rejected",
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 5))),
   ins (.cmp (.reg .rax) (.imm (.int64 0x59))), branch .nz "rejected", jump "next"]

/-- The size of the data: what the body holds after the checksum, or what its block declares. RSI
and R9 are the data and its size in the body, and R10 is the size it has in the output. -/
def sizeCode : Program :=
  [mark "data",
   load .r9 72, ins (.sub (.reg .r9) (.imm (.int64 4))), ins (.add (.reg .rsi) (.imm (.int64 4))),
   store 176 .rsi, store 184 .r9,
   ins (.mov (.reg .r10) (.reg .r9)),
   ins (.test (.reg .rcx) (.reg .rcx)), branch .nz "sized_data",
   ins (.mov (.reg .rdx) (.reg .rsi)), ins (.add (.reg .rdx) (.reg .r9)),
   const .r10 0, const .rcx 0,
   mark "varint",
   ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "rejected",
   ins (.movzx (w' := .W8) (.reg .r11) (.mem (at_ .rsi 0))), ins (.inc (.reg .rsi)),
   ins (.cmp (.reg .rcx) (.imm (.int64 28))), branch .nz "varint_byte",
   ins (.cmp (.reg .r11) (.imm (.int64 16))), branch .nc "rejected",
   mark "varint_byte",
   ins (.mov (.reg .rax) (.reg .r11)), ins (.and (.reg .rax) (.imm (.int64 127))),
   ins (.shl (.reg .rax) .cl), ins (.or (.reg .r10) (.reg .rax)),
   ins (.add (.reg .rcx) (.imm (.int64 7))),
   ins (.cmp (.reg .r11) (.imm (.int64 128))), branch .nc "varint",
   mark "sized_data",
   ins (.cmp (.reg .r10) (.imm (.int64 65537))), branch .nc "rejected",
   load .rax 32, load .rcx 16, ins (.sub (.reg .rcx) (.reg .rax)),
   ins (.cmp (.reg .rcx) (.reg .r10)), branch .c "rejected",
   load .rcx 88, ins (.sub (.reg .rcx) (.reg .rax)),
   ins (.cmp (.reg .rcx) (.reg .r10)), branch .c "room"]

/-- The data goes to the output with its checksum. -/
def dataCode : Program :=
  [load .rcx 80, ins (.add (.reg .rcx) (.reg .rax)), store 192 .rcx,
   ins (.lea .rdi (at_ .rbx 96)),
   load .rcx 48, ins (.test (.reg .rcx) (.reg .rcx)), branch .nz "stored",
   store 200 .r10,
   call Block.symbol,
   ins (.test (.reg .rax) (.reg .rax)), branch .nz "rejected",
   load .rax 32, load .rcx 80, ins (.add (.reg .rcx) (.reg .rax)), store 176 .rcx,
   ins (.lea .rdi (at_ .rbx 96)),
   call (CrcFold.symbol false), jump "compare",
   mark "stored",
   call (CrcFold.symbol true),
   mark "compare",
   load .rsi 64, load32 .rcx .rsi 0, load .rax 184, ins (.cmp (.reg .rax) (.reg .rcx)),
   branch .nz "rejected",
   load .rax 32, load .rcx 192, ins (.add (.reg .rax) (.reg .rcx)), store 32 .rax]

def results : Program :=
  [mark "next",
   load .rax 32, load .rcx 16, ins (.cmp (.reg .rax) (.reg .rcx)), branch .z "done"] ++ want 1 4 ++
  [mark "done", const .rax 0, jump "return",
   mark "room", ins (.add (.reg .rax) (.reg .r10)), store 56 .rax, const .rax 2, jump "return",
   mark "rejected", const .rax 3,
   mark "return", ins (.pop (.reg .rbx)), ins .ret]

def stepCode : Program :=
  entry ++ lengthCode ++ headerCode ++ bodyCode ++ sizeCode ++ dataCode ++ results

def program : Program :=
  stepCode ++ (CrcFold.program false ++ (CrcFold.program true ++ Block.program))

end SnappyAsm.X64.Receive
