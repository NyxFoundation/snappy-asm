.text
.globl nyx_snappy_v1_receive_step
.type nyx_snappy_v1_receive_step, @function
.type nyx_snappy_tag_table, @object
.p2align 6
nyx_snappy_v1_receive_step:
pushq %rbx
movq %rdi, %rbx
movq (%rbx), %rax
movq 64(%rbx), %rsi
cmpq $1, %rax
je .Lsnappy_receive_header
jae .Lsnappy_receive_body
movzbq (%rsi), %rax
movq 24(%rbx), %r8
cmpq $9, %r8
jne .Lsnappy_receive_digit
cmpq $2, %rax
jae .Lsnappy_receive_rejected
.Lsnappy_receive_digit:
movq %r8, %rcx
shlq $3, %rcx
subq %r8, %rcx
movq %rax, %rdx
andq $127, %rdx
shlq %cl, %rdx
movq 16(%rbx), %rcx
addq %rcx, %rdx
movq %rdx, 16(%rbx)
cmpq $128, %rax
jae .Lsnappy_receive_digits
movq 8(%rbx), %rcx
cmpq %rdx, %rcx
jb .Lsnappy_receive_rejected
movq $1, %rcx
movq %rcx, (%rbx)
movq $4, %rcx
movq %rcx, 56(%rbx)
movq $1, %rax
jmp .Lsnappy_receive_return
.Lsnappy_receive_digits:
incq %r8
movq %r8, 24(%rbx)
movq $0, %rcx
movq %rcx, (%rbx)
movq $1, %rcx
movq %rcx, 56(%rbx)
movq $1, %rax
jmp .Lsnappy_receive_return
.Lsnappy_receive_header:
movl (%rsi), %eax
movzx %al, %rcx
movq %rax, %rdx
shrq $8, %rdx
movq 40(%rbx), %r8
testq %r8, %r8
jne .Lsnappy_receive_sized
cmpq $255, %rcx
jne .Lsnappy_receive_rejected
.Lsnappy_receive_sized:
cmpq $76491, %rdx
jae .Lsnappy_receive_rejected
addq $4, %r8
addq %rdx, %r8
movq 16(%rbx), %r9
movq %r8, %r10
movq %r9, %r11
addq $1024, %r11
subq %r11, %r10
jb .Lsnappy_receive_within
movq %r10, %r11
addq %r11, %r11
addq %r10, %r11
addq %r11, %r11
cmpq %r11, %r9
jb .Lsnappy_receive_rejected
.Lsnappy_receive_within:
cmpq $2, %rcx
jae .Lsnappy_receive_other
cmpq $4, %rdx
jb .Lsnappy_receive_rejected
jmp .Lsnappy_receive_accepted
.Lsnappy_receive_other:
cmpq $128, %rcx
jb .Lsnappy_receive_rejected
cmpq $255, %rcx
jne .Lsnappy_receive_accepted
cmpq $6, %rdx
jne .Lsnappy_receive_rejected
.Lsnappy_receive_accepted:
movq %r8, 40(%rbx)
movq %rcx, 48(%rbx)
testq %rdx, %rdx
je .Lsnappy_receive_next
movq $2, %rcx
movq %rcx, (%rbx)
movq %rdx, 56(%rbx)
movq $1, %rax
jmp .Lsnappy_receive_return
.Lsnappy_receive_body:
movq 48(%rbx), %rcx
cmpq $2, %rcx
jb .Lsnappy_receive_data
cmpq $255, %rcx
jne .Lsnappy_receive_next
movl (%rsi), %eax
cmpq $1348554355, %rax
jne .Lsnappy_receive_rejected
movzbq 4(%rsi), %rax
cmpq $112, %rax
jne .Lsnappy_receive_rejected
movzbq 5(%rsi), %rax
cmpq $89, %rax
jne .Lsnappy_receive_rejected
jmp .Lsnappy_receive_next
.Lsnappy_receive_data:
movq 72(%rbx), %r9
subq $4, %r9
addq $4, %rsi
movq %rsi, 176(%rbx)
movq %r9, 184(%rbx)
movq %r9, %r10
testq %rcx, %rcx
jne .Lsnappy_receive_sized_data
movq %rsi, %rdx
addq %r9, %rdx
movq $0, %r10
movq $0, %rcx
.Lsnappy_receive_varint:
cmpq %rdx, %rsi
je .Lsnappy_receive_rejected
movzbq (%rsi), %r11
incq %rsi
cmpq $28, %rcx
jne .Lsnappy_receive_varint_byte
cmpq $16, %r11
jae .Lsnappy_receive_rejected
.Lsnappy_receive_varint_byte:
movq %r11, %rax
andq $127, %rax
shlq %cl, %rax
orq %rax, %r10
addq $7, %rcx
cmpq $128, %r11
jae .Lsnappy_receive_varint
.Lsnappy_receive_sized_data:
cmpq $65537, %r10
jae .Lsnappy_receive_rejected
movq 32(%rbx), %rax
movq 16(%rbx), %rcx
subq %rax, %rcx
cmpq %r10, %rcx
jb .Lsnappy_receive_rejected
movq 88(%rbx), %rcx
subq %rax, %rcx
cmpq %r10, %rcx
jb .Lsnappy_receive_room
movq 80(%rbx), %rcx
addq %rax, %rcx
movq %rcx, 192(%rbx)
lea 96(%rbx), %rdi
movq 48(%rbx), %rcx
testq %rcx, %rcx
jne .Lsnappy_receive_stored
movq %r10, 200(%rbx)
call nyx_snappy_v1_decompress_block
testq %rax, %rax
jne .Lsnappy_receive_rejected
movq 32(%rbx), %rax
movq 80(%rbx), %rcx
addq %rax, %rcx
movq %rcx, 176(%rbx)
lea 96(%rbx), %rdi
call nyx_snappy_v1_masked_crc32c_clmul
jmp .Lsnappy_receive_compare
.Lsnappy_receive_stored:
call nyx_snappy_v1_copy_crc32c_clmul
.Lsnappy_receive_compare:
movq 64(%rbx), %rsi
movl (%rsi), %ecx
movq 184(%rbx), %rax
cmpq %rcx, %rax
jne .Lsnappy_receive_rejected
movq 32(%rbx), %rax
movq 192(%rbx), %rcx
addq %rcx, %rax
movq %rax, 32(%rbx)
.Lsnappy_receive_next:
movq 32(%rbx), %rax
movq 16(%rbx), %rcx
cmpq %rcx, %rax
je .Lsnappy_receive_done
movq $1, %rcx
movq %rcx, (%rbx)
movq $4, %rcx
movq %rcx, 56(%rbx)
movq $1, %rax
jmp .Lsnappy_receive_return
.Lsnappy_receive_done:
movq $0, %rax
jmp .Lsnappy_receive_return
.Lsnappy_receive_room:
addq %r10, %rax
movq %rax, 56(%rbx)
movq $2, %rax
jmp .Lsnappy_receive_return
.Lsnappy_receive_rejected:
movq $3, %rax
.Lsnappy_receive_return:
popq %rbx
ret
nyx_snappy_v1_masked_crc32c_clmul:
movq 80(%rdi), %rsi
movq 88(%rdi), %r11
movq $4294967295, %r10
cmpq $128, %r11
jb .Lsnappy_fold_short
movq $7311508529481777152, %rax
movq %rax, %xmm8
movq $8365178193191108608, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqu (%rsi), %xmm9
movdqa %xmm9, %xmm0
movdqu 16(%rsi), %xmm9
movdqa %xmm9, %xmm1
movdqu 32(%rsi), %xmm9
movdqa %xmm9, %xmm2
movdqu 48(%rsi), %xmm9
movdqa %xmm9, %xmm3
movdqu 64(%rsi), %xmm9
movdqa %xmm9, %xmm4
movdqu 80(%rsi), %xmm9
movdqa %xmm9, %xmm5
movdqu 96(%rsi), %xmm9
movdqa %xmm9, %xmm6
movdqu 112(%rsi), %xmm9
movdqa %xmm9, %xmm7
movq %r10, %xmm9
pxor %xmm9, %xmm0
addq $128, %rsi
subq $128, %r11
cmpq $128, %r11
jb .Lsnappy_fold_join
.Lsnappy_fold_loop:
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
movdqu (%rsi), %xmm9
pxor %xmm9, %xmm0
movdqa %xmm1, %xmm9
pclmulqdq $0, %xmm8, %xmm1
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm1
movdqu 16(%rsi), %xmm9
pxor %xmm9, %xmm1
movdqa %xmm2, %xmm9
pclmulqdq $0, %xmm8, %xmm2
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm2
movdqu 32(%rsi), %xmm9
pxor %xmm9, %xmm2
movdqa %xmm3, %xmm9
pclmulqdq $0, %xmm8, %xmm3
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm3
movdqu 48(%rsi), %xmm9
pxor %xmm9, %xmm3
movdqa %xmm4, %xmm9
pclmulqdq $0, %xmm8, %xmm4
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm4
movdqu 64(%rsi), %xmm9
pxor %xmm9, %xmm4
movdqa %xmm5, %xmm9
pclmulqdq $0, %xmm8, %xmm5
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm5
movdqu 80(%rsi), %xmm9
pxor %xmm9, %xmm5
movdqa %xmm6, %xmm9
pclmulqdq $0, %xmm8, %xmm6
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm6
movdqu 96(%rsi), %xmm9
pxor %xmm9, %xmm6
movdqa %xmm7, %xmm9
pclmulqdq $0, %xmm8, %xmm7
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm7
movdqu 112(%rsi), %xmm9
pxor %xmm9, %xmm7
addq $128, %rsi
subq $128, %r11
cmpq $128, %r11
jae .Lsnappy_fold_loop
.Lsnappy_fold_join:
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
jmp .Lsnappy_fold_single
.Lsnappy_fold_short:
cmpq $16, %r11
jb .Lsnappy_fold_word
movq $3982298886646530048, %rax
movq %rax, %xmm8
movq $3562862082850291712, %rax
movq %rax, %xmm9
punpcklqdq %xmm9, %xmm8
movdqu (%rsi), %xmm9
movdqa %xmm9, %xmm0
movq %r10, %xmm9
pxor %xmm9, %xmm0
addq $16, %rsi
subq $16, %r11
.Lsnappy_fold_single:
cmpq $16, %r11
jb .Lsnappy_fold_reduce
movdqa %xmm0, %xmm9
pclmulqdq $0, %xmm8, %xmm0
pclmulqdq $17, %xmm8, %xmm9
pxor %xmm9, %xmm0
movdqu (%rsi), %xmm9
pxor %xmm9, %xmm0
addq $16, %rsi
subq $16, %r11
jmp .Lsnappy_fold_single
.Lsnappy_fold_reduce:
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
.Lsnappy_fold_word:
cmpq $8, %r11
jb .Lsnappy_fold_part
movq (%rsi), %rax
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
subq $8, %r11
.Lsnappy_fold_part:
testq %r11, %r11
je .Lsnappy_fold_finish
movq %r11, %rcx
shlq $3, %rcx
movq %r10, %r8
shrq %cl, %r8
negq %rcx
addq %r11, %rsi
cmpq $8, 88(%rdi)
jb .Lsnappy_fold_bytes
movq -8(%rsi), %r9
shrq %cl, %r9
jmp .Lsnappy_fold_last
.Lsnappy_fold_bytes:
movq $0, %r9
.Lsnappy_fold_byte:
shlq $8, %r9
decq %rsi
movzbq (%rsi), %rax
orq %rax, %r9
decq %r11
jne .Lsnappy_fold_byte
.Lsnappy_fold_last:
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
.Lsnappy_fold_finish:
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
nyx_snappy_v1_decompress_block:
movq 80(%rdi), %rsi
movq 88(%rdi), %rdx
movq %rsi, %r8
addq %rsi, %rdx
.Lsnappy_length_varint:
movq $0, %rax
movq $0, %rcx
.Lsnappy_length_loop:
cmpq %rdx, %rsi
je .Lsnappy_length_malformed
movzbq (%rsi), %r11
incq %rsi
cmpq $28, %rcx
jne .Lsnappy_length_byte
cmpq $15, %r11
ja .Lsnappy_length_malformed
.Lsnappy_length_byte:
cmpq $128, %r11
jb .Lsnappy_length_last
subq $128, %r11
shlq %cl, %r11
orq %r11, %rax
addq $7, %rcx
jmp .Lsnappy_length_loop
.Lsnappy_length_last:
shlq %cl, %r11
orq %r11, %rax
.Lsnappy_length_success:
movq %rax, %r10
movq %rsi, %r11
subq %r8, %r11
movq $0, %rax
jmp .Lsnappy_block_enter
.Lsnappy_length_malformed:
movq $1, %rax
movq $0, %r10
movq $0, %r11
.Lsnappy_length_return:
movq %rax, 80(%rdi)
movq %r10, 88(%rdi)
movq %r11, 96(%rdi)
ret
.Lsnappy_block_body:
movq 104(%rdi), %rax
cmpq %r10, %rax
jb .Lsnappy_block_capacity
movq 96(%rdi), %r8
movq %r8, %r9
.Lsnappy_block_slow:
cmpq %rdx, %rsi
je .Lsnappy_block_end
movzbq (%rsi), %rax
incq %rsi
movq %rax, %r11
shrq $2, %r11
andq $3, %rax
cmpq $0, %rax
je .Lsnappy_block_literal
cmpq $1, %rax
je .Lsnappy_block_copy1
cmpq $2, %rax
je .Lsnappy_block_copy2
jmp .Lsnappy_block_copy4
.Lsnappy_block_literal:
cmpq $60, %r11
jb .Lsnappy_block_literal_ready
subq $59, %r11
movq %rdx, %rax
subq %rsi, %rax
cmpq %r11, %rax
jb .Lsnappy_block_malformed
cmpq $1, %r11
je .Lsnappy_block_literal1
cmpq $2, %r11
je .Lsnappy_block_literal2
cmpq $3, %r11
je .Lsnappy_block_literal3
movl (%rsi), %r11d
addq $4, %rsi
jmp .Lsnappy_block_literal_ready
.Lsnappy_block_literal1:
movzbq (%rsi), %r11
incq %rsi
jmp .Lsnappy_block_literal_ready
.Lsnappy_block_literal2:
movzwq (%rsi), %r11
addq $2, %rsi
jmp .Lsnappy_block_literal_ready
.Lsnappy_block_literal3:
movzwq (%rsi), %r11
movzbq 2(%rsi), %rax
shlq $16, %rax
orq %rax, %r11
addq $3, %rsi
.Lsnappy_block_literal_ready:
incq %r11
cmpq %r11, %r10
jb .Lsnappy_block_malformed
movq %rdx, %rax
subq %rsi, %rax
cmpq %r11, %rax
jb .Lsnappy_block_malformed
subq %r11, %r10
.Lsnappy_block_literal128:
cmpq $128, %r11
jb .Lsnappy_block_literal8
movdqu (%rsi), %xmm0
movdqu %xmm0, (%r8)
movdqu 16(%rsi), %xmm0
movdqu %xmm0, 16(%r8)
movdqu 32(%rsi), %xmm0
movdqu %xmm0, 32(%r8)
movdqu 48(%rsi), %xmm0
movdqu %xmm0, 48(%r8)
movdqu 64(%rsi), %xmm0
movdqu %xmm0, 64(%r8)
movdqu 80(%rsi), %xmm0
movdqu %xmm0, 80(%r8)
movdqu 96(%rsi), %xmm0
movdqu %xmm0, 96(%r8)
movdqu 112(%rsi), %xmm0
movdqu %xmm0, 112(%r8)
addq $128, %rsi
addq $128, %r8
subq $128, %r11
jmp .Lsnappy_block_literal128
.Lsnappy_block_literal8:
cmpq $16, %r11
jb .Lsnappy_block_literal_finish
movq (%rsi), %rax
movq %rax, (%r8)
addq $8, %rsi
addq $8, %r8
subq $8, %r11
jmp .Lsnappy_block_literal8
.Lsnappy_block_literal_tail:
cmpq $0, %r11
je .Lsnappy_block_loop
movzbq (%rsi), %rax
movb %al, (%r8)
incq %rsi
incq %r8
decq %r11
jmp .Lsnappy_block_literal_tail
.Lsnappy_block_copy1:
cmpq %rdx, %rsi
je .Lsnappy_block_malformed
movq %r11, %rcx
shrq $3, %rcx
shlq $8, %rcx
andq $7, %r11
addq $4, %r11
movzbq (%rsi), %rax
orq %rax, %rcx
incq %rsi
jmp .Lsnappy_block_copy_ready
.Lsnappy_block_copy2:
movq %rdx, %rax
subq %rsi, %rax
cmpq $2, %rax
jb .Lsnappy_block_malformed
movzwq (%rsi), %rcx
addq $2, %rsi
incq %r11
jmp .Lsnappy_block_copy_ready
.Lsnappy_block_copy4:
movq %rdx, %rax
subq %rsi, %rax
cmpq $4, %rax
jb .Lsnappy_block_malformed
movl (%rsi), %ecx
addq $4, %rsi
incq %r11
.Lsnappy_block_copy_ready:
cmpq $0, %rcx
je .Lsnappy_block_malformed
movq %r8, %rax
subq %r9, %rax
cmpq %rcx, %rax
jb .Lsnappy_block_malformed
cmpq %r11, %r10
jb .Lsnappy_block_malformed
subq %r11, %r10
cmpq $1, %rcx
je .Lsnappy_block_repeat
cmpq $8, %rcx
jb .Lsnappy_block_copy_small
jmp .Lsnappy_block_copy8
.Lsnappy_block_copy_small:
cmpq $8, %r11
jb .Lsnappy_block_copy_tail
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
subq $8, %r11
movq %rcx, %rax
.Lsnappy_block_copy_period:
addq %rax, %rcx
cmpq $8, %rcx
jb .Lsnappy_block_copy_period
.Lsnappy_block_copy8:
cmpq $16, %r11
jb .Lsnappy_block_copy_finish
movq %r8, %rax
subq %rcx, %rax
movq (%rax), %rax
movq %rax, (%r8)
addq $8, %r8
subq $8, %r11
jmp .Lsnappy_block_copy8
.Lsnappy_block_copy_tail:
cmpq $0, %r11
je .Lsnappy_block_loop
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
decq %r11
jmp .Lsnappy_block_copy_tail
.Lsnappy_block_repeat:
movzbq -1(%r8), %rax
movq %rax, %rcx
shlq $8, %rcx
orq %rcx, %rax
movq %rax, %rcx
shlq $16, %rcx
orq %rcx, %rax
movq %rax, %rcx
shlq $32, %rcx
orq %rcx, %rax
.Lsnappy_block_repeat8:
cmpq $8, %r11
jb .Lsnappy_block_repeat_tail
movq %rax, (%r8)
addq $8, %r8
subq $8, %r11
jmp .Lsnappy_block_repeat8
.Lsnappy_block_repeat_tail:
cmpq $0, %r11
je .Lsnappy_block_loop
movb %al, (%r8)
incq %r8
decq %r11
jmp .Lsnappy_block_repeat_tail
.Lsnappy_block_finished:
cmpq $0, %r10
jne .Lsnappy_block_rejected
movq %r8, %r10
subq %r9, %r10
movq 88(%rdi), %r11
movq $0, %rax
jmp .Lsnappy_length_return
.Lsnappy_block_rejected:
movq %r8, %r10
subq %r9, %r10
movq $0, %r11
movq $1, %rax
jmp .Lsnappy_length_return
.Lsnappy_block_capacity:
movq $0, %r10
movq $0, %r11
movq $2, %rax
jmp .Lsnappy_length_return
.Lsnappy_block_literal_finish:
cmpq $8, %r11
jb .Lsnappy_block_literal_finish4
movq (%rsi), %rax
movq %rax, (%r8)
addq %r11, %rsi
addq %r11, %r8
movq -8(%rsi), %rax
movq %rax, -8(%r8)
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_literal_finish4:
cmpq $4, %r11
jb .Lsnappy_block_literal_finish2
movl (%rsi), %eax
movl %eax, (%r8)
addq %r11, %rsi
addq %r11, %r8
movl -4(%rsi), %eax
movl %eax, -4(%r8)
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_copy_finish:
cmpq $8, %r11
jb .Lsnappy_block_copy_finish4
movq %r8, %rax
subq %rcx, %rax
movq (%rax), %rax
movq %rax, (%r8)
addq %r11, %r8
movq %r8, %rax
subq %rcx, %rax
movq -8(%rax), %rax
movq %rax, -8(%r8)
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_copy_finish4:
cmpq $4, %r11
jb .Lsnappy_block_copy_finish2
movq %r8, %rax
subq %rcx, %rax
movl (%rax), %eax
movl %eax, (%r8)
addq %r11, %r8
movq %r8, %rax
subq %rcx, %rax
movl -4(%rax), %eax
movl %eax, -4(%r8)
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_literal_finish2:
cmpq $2, %r11
jb .Lsnappy_block_literal_one
movzwq (%rsi), %rax
movw %ax, (%r8)
addq %r11, %rsi
addq %r11, %r8
movzwq -2(%rsi), %rax
movw %ax, -2(%r8)
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_copy_finish2:
cmpq $2, %r11
jb .Lsnappy_block_copy_one
movq %r8, %rax
subq %rcx, %rax
movzwq (%rax), %rax
movw %ax, (%r8)
addq %r11, %r8
movq %r8, %rax
subq %rcx, %rax
movzwq -2(%rax), %rax
movw %ax, -2(%r8)
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_literal_one:
cmpq $0, %r11
je .Lsnappy_block_loop
movzbq (%rsi), %rax
movb %al, (%r8)
incq %rsi
incq %r8
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_copy_one:
cmpq $0, %r11
je .Lsnappy_block_loop
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq $0, %r11
jmp .Lsnappy_block_loop
.Lsnappy_block_enter:
movq %rbx, %xmm1
movq %r12, %xmm2
movq %r13, %xmm3
movq %r14, %xmm4
movq %r15, %xmm5
jmp .Lsnappy_block_body
.Lsnappy_block_end:
movq %xmm1, %rbx
movq %xmm2, %r12
movq %xmm3, %r13
movq %xmm4, %r14
movq %xmm5, %r15
jmp .Lsnappy_block_finished
.Lsnappy_block_malformed:
movq %xmm1, %rbx
movq %xmm2, %r12
movq %xmm3, %r13
movq %xmm4, %r14
movq %xmm5, %r15
jmp .Lsnappy_block_rejected
.Lsnappy_block_loop:
movq %rdx, %rax
subq %rsi, %rax
cmpq $80, %rax
jb .Lsnappy_block_slow
cmpq $80, %r10
jb .Lsnappy_block_slow
movzbq (%rsi), %rax
lea nyx_snappy_tag_table(%rip), %r15
movq (%r15,%rax,8), %r11
movl 1(%rsi), %ecx
movq %rax, %rbx
andq $3, %rbx
shrq $2, %rax
lea 2(%rsi,%rax,1), %r12
lea 1(%rsi,%rbx,1), %r13
lea 1(%rsi), %r14
movq %r11, %r15
shrq $32, %r15
andq %r15, %rcx
movq %r11, %r15
andq $65535, %r15
addq %r15, %rcx
shrq $16, %r11
andq $255, %r11
cmpq $16, %rcx
jb .Lsnappy_block_near
movq %r8, %r15
subq %r9, %r15
cmpq %rcx, %r15
jb .Lsnappy_block_slow
movq %r8, %r15
subq %rcx, %r15
cmpq $0, %rbx
cmove %r14, %r15
cmove %r12, %r13
movdqu (%r15), %xmm0
movdqu %xmm0, (%r8)
movdqu 16(%r15), %xmm0
movdqu %xmm0, 16(%r8)
cmpq $33, %r11
jb .Lsnappy_block_advance
movdqu 32(%r15), %xmm0
movdqu %xmm0, 32(%r8)
movdqu 48(%r15), %xmm0
movdqu %xmm0, 48(%r8)
.Lsnappy_block_advance:
movq %r13, %rsi
addq %r11, %r8
subq %r11, %r10
jmp .Lsnappy_block_loop
.Lsnappy_block_near:
cmpq $1, %rcx
jne .Lsnappy_block_long
cmpq %r9, %r8
je .Lsnappy_block_slow
movzbq -1(%r8), %rax
movq $72340172838076673, %rcx
imulq %rcx, %rax
movq %rax, %xmm0
punpcklqdq %xmm0, %xmm0
movdqu %xmm0, (%r8)
movdqu %xmm0, 16(%r8)
movdqu %xmm0, 32(%r8)
movdqu %xmm0, 48(%r8)
jmp .Lsnappy_block_advance
.Lsnappy_block_long:
movzbq (%rsi), %rax
cmpq $240, %rax
jne .Lsnappy_block_slow
movq %rdx, %rax
subq %rsi, %rax
cmpq $288, %rax
jb .Lsnappy_block_slow
cmpq $288, %r10
jb .Lsnappy_block_slow
movzbq 1(%rsi), %r11
incq %r11
addq $2, %rsi
movdqu (%rsi), %xmm0
movdqu %xmm0, (%r8)
movdqu 16(%rsi), %xmm0
movdqu %xmm0, 16(%r8)
movdqu 32(%rsi), %xmm0
movdqu %xmm0, 32(%r8)
movdqu 48(%rsi), %xmm0
movdqu %xmm0, 48(%r8)
movdqu 64(%rsi), %xmm0
movdqu %xmm0, 64(%r8)
movdqu 80(%rsi), %xmm0
movdqu %xmm0, 80(%r8)
movdqu 96(%rsi), %xmm0
movdqu %xmm0, 96(%r8)
movdqu 112(%rsi), %xmm0
movdqu %xmm0, 112(%r8)
cmpq $129, %r11
jb .Lsnappy_block_long_done
movdqu 128(%rsi), %xmm0
movdqu %xmm0, 128(%r8)
movdqu 144(%rsi), %xmm0
movdqu %xmm0, 144(%r8)
movdqu 160(%rsi), %xmm0
movdqu %xmm0, 160(%r8)
movdqu 176(%rsi), %xmm0
movdqu %xmm0, 176(%r8)
movdqu 192(%rsi), %xmm0
movdqu %xmm0, 192(%r8)
movdqu 208(%rsi), %xmm0
movdqu %xmm0, 208(%r8)
movdqu 224(%rsi), %xmm0
movdqu %xmm0, 224(%r8)
movdqu 240(%rsi), %xmm0
movdqu %xmm0, 240(%r8)
.Lsnappy_block_long_done:
addq %r11, %rsi
addq %r11, %r8
subq %r11, %r10
jmp .Lsnappy_block_loop
nyx_snappy_tag_table:
.byte 16, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 255, 0, 0, 0, 0, 0, 1, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 255, 0, 0, 0, 0, 0, 2, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 3, 0, 0, 0, 0, 0, 0, 0, 6, 0, 255, 0, 0, 0, 0, 0, 3, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 255, 0, 0, 0, 0, 0, 4, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 5, 0, 0, 0, 0, 0, 0, 0, 8, 0, 255, 0, 0, 0, 0, 0, 5, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 255, 0, 0, 0, 0, 0, 6, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 7, 0, 0, 0, 0, 0, 0, 0, 10, 0, 255, 0, 0, 0, 0, 0, 7, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 8, 0, 0, 0, 0, 0, 0, 0, 11, 0, 255, 0, 0, 0, 0, 0, 8, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 9, 0, 0, 0, 0, 0, 0, 1, 4, 0, 255, 0, 0, 0, 0, 0, 9, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 10, 0, 0, 0, 0, 0, 0, 1, 5, 0, 255, 0, 0, 0, 0, 0, 10, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 11, 0, 0, 0, 0, 0, 0, 1, 6, 0, 255, 0, 0, 0, 0, 0, 11, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 12, 0, 0, 0, 0, 0, 0, 1, 7, 0, 255, 0, 0, 0, 0, 0, 12, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 13, 0, 0, 0, 0, 0, 0, 1, 8, 0, 255, 0, 0, 0, 0, 0, 13, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 14, 0, 0, 0, 0, 0, 0, 1, 9, 0, 255, 0, 0, 0, 0, 0, 14, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 15, 0, 0, 0, 0, 0, 0, 1, 10, 0, 255, 0, 0, 0, 0, 0, 15, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0, 0, 0, 0, 0, 1, 11, 0, 255, 0, 0, 0, 0, 0, 16, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 17, 0, 0, 0, 0, 0, 0, 2, 4, 0, 255, 0, 0, 0, 0, 0, 17, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 18, 0, 0, 0, 0, 0, 0, 2, 5, 0, 255, 0, 0, 0, 0, 0, 18, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 6, 0, 255, 0, 0, 0, 0, 0, 19, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 20, 0, 0, 0, 0, 0, 0, 2, 7, 0, 255, 0, 0, 0, 0, 0, 20, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 21, 0, 0, 0, 0, 0, 0, 2, 8, 0, 255, 0, 0, 0, 0, 0, 21, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 22, 0, 0, 0, 0, 0, 0, 2, 9, 0, 255, 0, 0, 0, 0, 0, 22, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 23, 0, 0, 0, 0, 0, 0, 2, 10, 0, 255, 0, 0, 0, 0, 0, 23, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 24, 0, 0, 0, 0, 0, 0, 2, 11, 0, 255, 0, 0, 0, 0, 0, 24, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 25, 0, 0, 0, 0, 0, 0, 3, 4, 0, 255, 0, 0, 0, 0, 0, 25, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 26, 0, 0, 0, 0, 0, 0, 3, 5, 0, 255, 0, 0, 0, 0, 0, 26, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 27, 0, 0, 0, 0, 0, 0, 3, 6, 0, 255, 0, 0, 0, 0, 0, 27, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 28, 0, 0, 0, 0, 0, 0, 3, 7, 0, 255, 0, 0, 0, 0, 0, 28, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 29, 0, 0, 0, 0, 0, 0, 3, 8, 0, 255, 0, 0, 0, 0, 0, 29, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 30, 0, 0, 0, 0, 0, 0, 3, 9, 0, 255, 0, 0, 0, 0, 0, 30, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 31, 0, 0, 0, 0, 0, 0, 3, 10, 0, 255, 0, 0, 0, 0, 0, 31, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 0, 0, 0, 0, 0, 3, 11, 0, 255, 0, 0, 0, 0, 0, 32, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 33, 0, 0, 0, 0, 0, 0, 4, 4, 0, 255, 0, 0, 0, 0, 0, 33, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 34, 0, 0, 0, 0, 0, 0, 4, 5, 0, 255, 0, 0, 0, 0, 0, 34, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 35, 0, 0, 0, 0, 0, 0, 4, 6, 0, 255, 0, 0, 0, 0, 0, 35, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 36, 0, 0, 0, 0, 0, 0, 4, 7, 0, 255, 0, 0, 0, 0, 0, 36, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 37, 0, 0, 0, 0, 0, 0, 4, 8, 0, 255, 0, 0, 0, 0, 0, 37, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 38, 0, 0, 0, 0, 0, 0, 4, 9, 0, 255, 0, 0, 0, 0, 0, 38, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 39, 0, 0, 0, 0, 0, 0, 4, 10, 0, 255, 0, 0, 0, 0, 0, 39, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 40, 0, 0, 0, 0, 0, 0, 4, 11, 0, 255, 0, 0, 0, 0, 0, 40, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 41, 0, 0, 0, 0, 0, 0, 5, 4, 0, 255, 0, 0, 0, 0, 0, 41, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 42, 0, 0, 0, 0, 0, 0, 5, 5, 0, 255, 0, 0, 0, 0, 0, 42, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 43, 0, 0, 0, 0, 0, 0, 5, 6, 0, 255, 0, 0, 0, 0, 0, 43, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 44, 0, 0, 0, 0, 0, 0, 5, 7, 0, 255, 0, 0, 0, 0, 0, 44, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 45, 0, 0, 0, 0, 0, 0, 5, 8, 0, 255, 0, 0, 0, 0, 0, 45, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 46, 0, 0, 0, 0, 0, 0, 5, 9, 0, 255, 0, 0, 0, 0, 0, 46, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 47, 0, 0, 0, 0, 0, 0, 5, 10, 0, 255, 0, 0, 0, 0, 0, 47, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 48, 0, 0, 0, 0, 0, 0, 5, 11, 0, 255, 0, 0, 0, 0, 0, 48, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 49, 0, 0, 0, 0, 0, 0, 6, 4, 0, 255, 0, 0, 0, 0, 0, 49, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 50, 0, 0, 0, 0, 0, 0, 6, 5, 0, 255, 0, 0, 0, 0, 0, 50, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 51, 0, 0, 0, 0, 0, 0, 6, 6, 0, 255, 0, 0, 0, 0, 0, 51, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 52, 0, 0, 0, 0, 0, 0, 6, 7, 0, 255, 0, 0, 0, 0, 0, 52, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 53, 0, 0, 0, 0, 0, 0, 6, 8, 0, 255, 0, 0, 0, 0, 0, 53, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 54, 0, 0, 0, 0, 0, 0, 6, 9, 0, 255, 0, 0, 0, 0, 0, 54, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 55, 0, 0, 0, 0, 0, 0, 6, 10, 0, 255, 0, 0, 0, 0, 0, 55, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 56, 0, 0, 0, 0, 0, 0, 6, 11, 0, 255, 0, 0, 0, 0, 0, 56, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 57, 0, 0, 0, 0, 0, 0, 7, 4, 0, 255, 0, 0, 0, 0, 0, 57, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 58, 0, 0, 0, 0, 0, 0, 7, 5, 0, 255, 0, 0, 0, 0, 0, 58, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 59, 0, 0, 0, 0, 0, 0, 7, 6, 0, 255, 0, 0, 0, 0, 0, 59, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 60, 0, 0, 0, 0, 0, 0, 7, 7, 0, 255, 0, 0, 0, 0, 0, 60, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 255, 0, 0, 0, 0, 0, 61, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 255, 0, 0, 0, 0, 0, 62, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 255, 0, 0, 0, 0, 0, 63, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 255, 0, 0, 0, 0, 0, 64, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
.size nyx_snappy_v1_receive_step, nyx_snappy_tag_table-nyx_snappy_v1_receive_step
.size nyx_snappy_tag_table, 2048
.section .note.GNU-stack,"",@progbits
