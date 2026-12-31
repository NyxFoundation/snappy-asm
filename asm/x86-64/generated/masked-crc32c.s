.text
.globl nyx_snappy_v1_masked_crc32c
.type nyx_snappy_v1_masked_crc32c, @function
nyx_snappy_v1_masked_crc32c:
movq 80(%rdi), %rsi
movq 88(%rdi), %rdx
movq %rdx, %r11
movq $4294967295, %r10
movq $2197175160, %r9
.Lsnappy_crc_loop:
testq %rdx, %rdx
je .Lsnappy_crc_finish
movzbq (%rsi), %rax
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
movq %r10, %rax
andq $1, %rax
negq %rax
andq %r9, %rax
shrq $1, %r10
xorq %rax, %r10
incq %rsi
decq %rdx
jmp .Lsnappy_crc_loop
.Lsnappy_crc_finish:
movq $4294967295, %rcx
xorq %rcx, %r10
movq %r10, %rax
shrq $15, %rax
shlq $17, %r10
orq %rax, %r10
movq $2726488792, %r9
addq %r9, %r10
andq %rcx, %r10
movq $0, %rax
movq %rax, 80(%rdi)
movq %r10, 88(%rdi)
movq %r11, 96(%rdi)
ret
.size nyx_snappy_v1_masked_crc32c, .-nyx_snappy_v1_masked_crc32c
.section .note.GNU-stack,"",@progbits
