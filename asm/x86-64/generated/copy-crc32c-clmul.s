.text
.globl nyx_snappy_v1_copy_crc32c_clmul
.type nyx_snappy_v1_copy_crc32c_clmul, @function
.p2align 6
nyx_snappy_v1_copy_crc32c_clmul:
movq 80(%rdi), %rsi
movq 88(%rdi), %r11
movq 96(%rdi), %rdx
movq $4294967295, %r10
cmpq $128, %r11
jb .Lsnappy_copy_short
movq $7311508529481777152, %rax
movq %rax, %xmm8
movq $8365178193191108608, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqu (%rsi), %xmm9
movdqu %xmm9, (%rdx)
movdqa %xmm9, %xmm0
movdqu 16(%rsi), %xmm9
movdqu %xmm9, 16(%rdx)
movdqa %xmm9, %xmm1
movdqu 32(%rsi), %xmm9
movdqu %xmm9, 32(%rdx)
movdqa %xmm9, %xmm2
movdqu 48(%rsi), %xmm9
movdqu %xmm9, 48(%rdx)
movdqa %xmm9, %xmm3
movdqu 64(%rsi), %xmm9
movdqu %xmm9, 64(%rdx)
movdqa %xmm9, %xmm4
movdqu 80(%rsi), %xmm9
movdqu %xmm9, 80(%rdx)
movdqa %xmm9, %xmm5
movdqu 96(%rsi), %xmm9
movdqu %xmm9, 96(%rdx)
movdqa %xmm9, %xmm6
movdqu 112(%rsi), %xmm9
movdqu %xmm9, 112(%rdx)
movdqa %xmm9, %xmm7
movq %r10, %xmm9
pxor %xmm9, %xmm0
addq $128, %rsi
addq $128, %rdx
subq $128, %r11
cmpq $128, %r11
jb .Lsnappy_copy_join
.Lsnappy_copy_loop:
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
movdqu (%rsi), %xmm9
movdqu %xmm9, (%rdx)
pxor %xmm9, %xmm0
movdqa %xmm1, %xmm9
pclmulqdq $0, %xmm8, %xmm1
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm1
movdqu 16(%rsi), %xmm9
movdqu %xmm9, 16(%rdx)
pxor %xmm9, %xmm1
movdqa %xmm2, %xmm9
pclmulqdq $0, %xmm8, %xmm2
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm2
movdqu 32(%rsi), %xmm9
movdqu %xmm9, 32(%rdx)
pxor %xmm9, %xmm2
movdqa %xmm3, %xmm9
pclmulqdq $0, %xmm8, %xmm3
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm3
movdqu 48(%rsi), %xmm9
movdqu %xmm9, 48(%rdx)
pxor %xmm9, %xmm3
movdqa %xmm4, %xmm9
pclmulqdq $0, %xmm8, %xmm4
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm4
movdqu 64(%rsi), %xmm9
movdqu %xmm9, 64(%rdx)
pxor %xmm9, %xmm4
movdqa %xmm5, %xmm9
pclmulqdq $0, %xmm8, %xmm5
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm5
movdqu 80(%rsi), %xmm9
movdqu %xmm9, 80(%rdx)
pxor %xmm9, %xmm5
movdqa %xmm6, %xmm9
pclmulqdq $0, %xmm8, %xmm6
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm6
movdqu 96(%rsi), %xmm9
movdqu %xmm9, 96(%rdx)
pxor %xmm9, %xmm6
movdqa %xmm7, %xmm9
pclmulqdq $0, %xmm8, %xmm7
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm7
movdqu 112(%rsi), %xmm9
movdqu %xmm9, 112(%rdx)
pxor %xmm9, %xmm7
addq $128, %rsi
addq $128, %rdx
subq $128, %r11
cmpq $128, %r11
jae .Lsnappy_copy_loop
.Lsnappy_copy_join:
movq $3982298886646530048, %rax
movq %rax, %xmm8
movq $3562862082850291712, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
pxor %xmm1, %xmm0
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
pxor %xmm2, %xmm0
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
pxor %xmm3, %xmm0
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
pxor %xmm4, %xmm0
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
pxor %xmm5, %xmm0
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
pxor %xmm6, %xmm0
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
pxor %xmm7, %xmm0
jmp .Lsnappy_copy_single
.Lsnappy_copy_short:
cmpq $16, %r11
jb .Lsnappy_copy_word
movq $3982298886646530048, %rax
movq %rax, %xmm8
movq $3562862082850291712, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqu (%rsi), %xmm9
movdqu %xmm9, (%rdx)
movdqa %xmm9, %xmm0
movq %r10, %xmm9
pxor %xmm9, %xmm0
addq $16, %rsi
addq $16, %rdx
subq $16, %r11
.Lsnappy_copy_single:
cmpq $16, %r11
jb .Lsnappy_copy_reduce
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
movdqu (%rsi), %xmm9
movdqu %xmm9, (%rdx)
pxor %xmm9, %xmm0
addq $16, %rsi
addq $16, %rdx
subq $16, %r11
jmp .Lsnappy_copy_single
.Lsnappy_copy_reduce:
movq $5277230469828575232, %rax
movq %rax, %xmm8
movq $4294967296, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
movq $-2502406310683738112, %rax
movq %rax, %xmm8
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm9
pxor %xmm0, %xmm9
punpckhqdq %xmm9, %xmm9
movq %xmm9, %r10
movq $3735491569, %rax
movq %rax, %xmm8
movq $4394350321, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movd %r10d, %xmm9
pclmulqdq $0, %xmm8, %xmm9
movd %xmm9, %eax
movd %eax, %xmm9
pclmulqdq $16, %xmm8, %xmm9
movq %xmm9, %rax
xorq %rax, %r10
shrq $32, %r10
.Lsnappy_copy_word:
cmpq $8, %r11
jb .Lsnappy_copy_part
movq (%rsi), %rax
movq %rax, (%rdx)
xorq %rax, %r10
movq %r10, %xmm9
pxor %xmm0, %xmm0
punpcklqdq %xmm9, %xmm0
movq $5277230469828575232, %rax
movq %rax, %xmm8
movq $4294967296, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
movq $-2502406310683738112, %rax
movq %rax, %xmm8
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm9
pxor %xmm0, %xmm9
punpckhqdq %xmm9, %xmm9
movq %xmm9, %r10
movq $3735491569, %rax
movq %rax, %xmm8
movq $4394350321, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movd %r10d, %xmm9
pclmulqdq $0, %xmm8, %xmm9
movd %xmm9, %eax
movd %eax, %xmm9
pclmulqdq $16, %xmm8, %xmm9
movq %xmm9, %rax
xorq %rax, %r10
shrq $32, %r10
addq $8, %rsi
addq $8, %rdx
subq $8, %r11
.Lsnappy_copy_part:
testq %r11, %r11
je .Lsnappy_copy_finish
movq %r11, %rcx
shlq $3, %rcx
movq %r10, %r8
shrq %cl, %r8
negq %rcx
addq %r11, %rsi
addq %r11, %rdx
cmpq $8, 88(%rdi)
jb .Lsnappy_copy_bytes
movq -8(%rsi), %r9
movq %r9, -8(%rdx)
shrq %cl, %r9
jmp .Lsnappy_copy_last
.Lsnappy_copy_bytes:
movq $0, %r9
.Lsnappy_copy_byte:
shlq $8, %r9
decq %rsi
movzbq (%rsi), %rax
decq %rdx
movb %al, (%rdx)
orq %rax, %r9
decq %r11
jne .Lsnappy_copy_byte
.Lsnappy_copy_last:
xorq %r10, %r9
shlq %cl, %r9
movq %r9, %xmm9
pxor %xmm0, %xmm0
punpcklqdq %xmm9, %xmm0
movq $5277230469828575232, %rax
movq %rax, %xmm8
movq $4294967296, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
movq $-2502406310683738112, %rax
movq %rax, %xmm8
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm9
pxor %xmm0, %xmm9
punpckhqdq %xmm9, %xmm9
movq %xmm9, %r10
movq $3735491569, %rax
movq %rax, %xmm8
movq $4394350321, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movd %r10d, %xmm9
pclmulqdq $0, %xmm8, %xmm9
movd %xmm9, %eax
movd %eax, %xmm9
pclmulqdq $16, %xmm8, %xmm9
movq %xmm9, %rax
xorq %rax, %r10
shrq $32, %r10
xorq %r8, %r10
.Lsnappy_copy_finish:
movq 88(%rdi), %r11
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
.size nyx_snappy_v1_copy_crc32c_clmul, .-nyx_snappy_v1_copy_crc32c_clmul
.section .note.GNU-stack,"",@progbits
