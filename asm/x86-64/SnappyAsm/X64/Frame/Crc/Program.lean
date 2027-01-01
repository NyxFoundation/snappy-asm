module

public import SnappyAsm.X64.Common.Program
public import SnappyAsm.Spec.CrcTable

@[expose] public section
namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64

def symbol : String := "nyx_snappy_v1_masked_crc32c"
def tableSymbol : String := "nyx_snappy_crc32c_table"
abbrev ins32 (op : Operation .W32) : Directive := .instr (.regular .W64 .W32 op)
abbrev r32 (reg : Reg64) : Reg .W32 := .low reg .W32
abbrev indexAt (reg : Reg64) (slice : Nat) : AddrExpr :=
  ⟨some (.reg .r8), some ⟨reg, .W32⟩, .int64 (.ofNat (slice * 1024))⟩

/-- Two independent CRC accumulators expose load/XOR parallelism. -/
def pairCode (index : Nat) : Program :=
  [ins32 (.movzx (w' := .W8) (.reg (r32 .rcx)) (.reg (.low .rax .W8))),
   ins32 (.xor (.reg (r32 .r10)) (.mem (indexAt .rcx (15 - index)))),
   ins32 (.movzx (w' := .W8) (.reg (r32 .rcx)) (.reg (.low .rdx .W8))),
   ins32 (.xor (.reg (r32 .r9)) (.mem (indexAt .rcx (7 - index))))] ++
  if index < 7 then
    [ins (.shr (.reg .rax) (.imm8 (.int64 8))),
     ins (.shr (.reg .rdx) (.imm8 (.int64 8)))] else []

def bulkCode : Program :=
  [.label ".Lsnappy_crc_bulk",
   ins (.mov (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.mov (.reg .rdx) (.mem (at_ .rsi 8))),
   ins (.xor (.reg .rax) (.reg .r10)),
   ins32 (.xor (.reg (r32 .r10)) (.reg (r32 .r10))),
   ins32 (.xor (.reg (r32 .r9)) (.reg (r32 .r9)))] ++
  ((List.range 8).map pairCode).flatten ++
  [ins32 (.xor (.reg (r32 .r10)) (.reg (r32 .r9))),
   ins (.add (.reg .rsi) (.imm (.int64 16))),
   ins (.sub (.reg .r11) (.imm (.int64 16))),
   ins (.cmp (.reg .r11) (.imm (.int64 16))),
   ins (.jcc .nc ".Lsnappy_crc_bulk")]

def tailCode : Program :=
  [.label ".Lsnappy_crc_tail",
   ins (.test (.reg .r11) (.reg .r11)),
   ins (.jcc .z ".Lsnappy_crc_finish"),
   ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0))),
   ins (.xor (.reg .rax) (.reg .r10)),
   ins (.and (.reg .rax) (.imm (.int64 255))),
   ins (.shr (.reg .r10) (.imm8 (.int64 8))),
   ins32 (.xor (.reg (r32 .r10)) (.mem (indexAt .rax 0))),
   ins (.inc (.reg .rsi)), ins (.dec (.reg .r11)),
   ins (.jmp (.rel (.sub (.label ".Lsnappy_crc_tail") .after_current_instruction)))]

/-- Finishes the register in R10, masks it, and returns it with the length. -/
def publishCode : Program :=
  [ins (.mov (.reg .r11) (.mem (at_ .rdi 88))),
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

def finishCode : Program := .label ".Lsnappy_crc_finish" :: publishCode

/-- Loads the input, its length and the initial register from the context. -/
def entryCode : Program :=
  [.label symbol,
   ins (.mov (.reg .rsi) (.mem (at_ .rdi 80))),
   ins (.mov (.reg .r11) (.mem (at_ .rdi 88))),
   ins (.mov (.reg .r10) (.imm (.int64 0xffffffff)))]

/-- Continues the register in R10 over the R11 bytes at RSI, publishes the masked checksum and
returns. The folding programs end in it too. -/
def loopCode : Program :=
  [ins (.lea .r8 ⟨some .rip, none,
     .sub (.label tableSymbol) .after_current_instruction⟩),
   ins (.cmp (.reg .r11) (.imm (.int64 16))),
   ins (.jcc .c ".Lsnappy_crc_tail")] ++
  bulkCode ++ tailCode ++ finishCode ++
  [.label tableSymbol]

def tableProgram : Program := loopCode ++ [.byteArray ⟨SnappyAsm.Spec.crcTableBytes.toArray⟩]

def program : Program := entryCode ++ tableProgram

/-- The instructions and labels, without the table. -/
def code : Program := entryCode ++ loopCode

theorem program_code :
    program = code ++ [.byteArray ⟨SnappyAsm.Spec.crcTableBytes.toArray⟩] := by
  rw [program, tableProgram, code, List.append_assoc]

end SnappyAsm.X64.Frame.Crc
