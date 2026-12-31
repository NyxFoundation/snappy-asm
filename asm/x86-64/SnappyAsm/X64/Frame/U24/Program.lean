module

public import SnappyAsm.X64.Common.Program

@[expose] public section
namespace SnappyAsm.X64.Frame.U24

open Kraken.X64

def readSymbol : String := "nyx_snappy_v1_read_u24_le"
def writeSymbol : String := "nyx_snappy_v1_write_u24_le"

/-- Word 10 points to exactly three readable bytes; returns status/value/3. -/
def readProgram : Program :=
  [.label readSymbol,
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))),
   ins (.movzx (w' := .W8) (.reg .r10) (.mem (at_ .rsi 0))),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 1))),
   ins (.shl (.reg .rax) (.imm8 (.int64 8))),
   ins (.or (.reg .r10) (.reg .rax)),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 2))),
   ins (.shl (.reg .rax) (.imm8 (.int64 16))),
   ins (.or (.reg .r10) (.reg .rax)),
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.imm (.int64 3))),
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

/-- Word 10 is the full u64 value; word 11 points to three writable bytes.
Success returns status/length/reserved = 0/3/0. Overflow returns 1/0/0
without changing the output buffer. -/
def writeProgram : Program :=
  [.label writeSymbol,
   ins (.mov (.reg .rax) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rdx) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r10) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.imm (.int64 0))),
   ins (.cmp (.reg .rax) (.imm (.int64 16777216))),
   ins (.jcc .ae ".Lsnappy_u24_overflow"),
   .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 0)) (.reg .al))),
   ins (.shr (.reg .rax) (.imm8 (.int64 8))),
   .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 1)) (.reg .al))),
   ins (.shr (.reg .rax) (.imm8 (.int64 8))),
   .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 2)) (.reg .al))),
   ins (.mov (.reg .r10) (.imm (.int64 3))),
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.jmp (.rel (.sub (.label ".Lsnappy_u24_return") .after_current_instruction))),
   .label ".Lsnappy_u24_overflow",
   ins (.mov (.reg .rax) (.imm (.int64 1))),
   .label ".Lsnappy_u24_return",
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

end SnappyAsm.X64.Frame.U24
