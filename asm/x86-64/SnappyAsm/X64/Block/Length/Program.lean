module

public import SnappyAsm.X64.Common.Program

/-! A u32 Snappy length decoder. The symbol versions the ABI; the context has no header.
Words 10/11 carry a borrowed input span; words 10/11/12 return status/value/count.
All other words are opaque and preserved. Only caller-saved registers are used. -/

@[expose] public section

namespace SnappyAsm.X64.Block.Length

open Kraken.X64

def symbol : String := "nyx_snappy_v1_block_length"
def label (name : String) : String := ".Lsnappy_length_" ++ name
abbrev mark (name : String) : Directive := .label (label name)
abbrev jump (name : String) : Directive :=
  ins (.jmp (.rel (.sub (.label (label name)) .after_current_instruction)))
abbrev branch (cc : CondCode) (name : String) : Directive := ins (.jcc cc (label name))

def initialization : Program :=
  [.label symbol,
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rdx) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r8) (.reg .rsi)),
   ins (.add (.reg .rdx) (.reg .rsi))]

def varint : Program :=
  [mark "varint",
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.reg .rcx) (.imm (.int64 0))),
   mark "loop",
   ins (.cmp (.reg .rsi) (.reg .rdx)), branch .z "malformed",
   ins (.movzx (w' := .W8) (.reg .r11) (.mem (at_ .rsi 0))),
   ins (.inc (.reg .rsi)),
   ins (.cmp (.reg .rcx) (.imm (.int64 28))), branch .nz "byte",
   ins (.cmp (.reg .r11) (.imm (.int64 15))), branch .a "malformed",
   mark "byte",
   ins (.cmp (.reg .r11) (.imm (.int64 128))), branch .c "last",
   ins (.sub (.reg .r11) (.imm (.int64 128))),
   ins (.shl (.reg .r11) .cl),
   ins (.or (.reg .rax) (.reg .r11)),
   ins (.add (.reg .rcx) (.imm (.int64 7))), jump "loop",
   mark "last",
   ins (.shl (.reg .r11) .cl),
   ins (.or (.reg .rax) (.reg .r11))]

def results : Program :=
  [mark "success",
   ins (.mov (.reg .r10) (.reg .rax)),
   ins (.mov (.reg .r11) (.reg .rsi)),
   ins (.sub (.reg .r11) (.reg .r8)),
   ins (.mov (.reg .rax) (.imm (.int64 0))), jump "return",
   mark "malformed",
   ins (.mov (.reg .rax) (.imm (.int64 1))),
   ins (.mov (.reg .r10) (.imm (.int64 0))),
   ins (.mov (.reg .r11) (.imm (.int64 0))),
   mark "return",
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

def program : Program := initialization ++ varint ++ results

end SnappyAsm.X64.Block.Length
