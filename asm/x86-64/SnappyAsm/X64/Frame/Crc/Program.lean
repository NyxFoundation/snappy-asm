module

public import SnappyAsm.X64.Common.Program

@[expose] public section
namespace SnappyAsm.X64.Frame.Crc

def symbol : String := "nyx_snappy_v1_masked_crc32c"

/-- Branchless reflected Castagnoli bit update. R9 holds the polynomial. -/
def bitCode : Program :=
  [ins (.mov (.reg .rax) (.reg .r10)),
   ins (.and (.reg .rax) (.imm (.int64 1))),
   ins (.neg (.reg .rax)),
   ins (.and (.reg .rax) (.reg .r9)),
   ins (.shr (.reg .r10) (.imm8 (.int64 1))),
   ins (.xor (.reg .r10) (.reg .rax))]

/-- Context inputs are pointer/length in words 10/11. Results are status zero,
the zero-extended masked CRC, and consumed length in words 10/11/12. Empty
input never dereferences the input pointer. No scratch buffer is needed. -/
def program : Program :=
  [.label symbol,
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .rdx) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r11) (.reg .rdx)),
   ins (.mov (.reg .r10) (.imm (.int64 0xffffffff))),
   ins (.mov (.reg .r9) (.imm (.int64 0x82f63b78))),
   .label ".Lsnappy_crc_loop",
   ins (.test (.reg .rdx) (.reg .rdx)),
   ins (.jcc .z ".Lsnappy_crc_finish"),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.xor (.reg .r10) (.reg .rax))] ++
  (List.replicate 8 bitCode).flatten ++
  [ins (.inc (.reg .rsi)), ins (.dec (.reg .rdx)),
   ins (.jmp (.rel (.sub (.label ".Lsnappy_crc_loop") .after_current_instruction))),
   .label ".Lsnappy_crc_finish",
   ins (.mov (.reg .rcx) (.imm (.int64 0xffffffff))),
   ins (.xor (.reg .r10) (.reg .rcx)),
   ins (.mov (.reg .rax) (.reg .r10)),
   ins (.shr (.reg .rax) (.imm8 (.int64 15))),
   ins (.shl (.reg .r10) (.imm8 (.int64 17))),
   ins (.or (.reg .r10) (.reg .rax)),
   ins (.mov (.reg .r9) (.imm (.int64 0xa282ead8))),
   ins (.add (.reg .r10) (.reg .r9)),
   ins (.and (.reg .r10) (.reg .rcx)),
   ins (.mov (.reg .rax) (.imm (.int64 0))),
   ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

end SnappyAsm.X64.Frame.Crc
