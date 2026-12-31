# Unproved prototype, printed from its Lean source: a fast path per tag in front of the proved block decoder.
.text
.globl prototype_fast_decode
.type prototype_fast_decode, @function
.p2align 6
prototype_fast_decode:
movq 80(%rdi), %rsi
movq 88(%rdi), %rdx
movq %rsi, %r8
addq %rsi, %rdx
.Lfastdec_length_varint:
movq $0, %rax
movq $0, %rcx
.Lfastdec_length_loop:
cmpq %rdx, %rsi
je .Lfastdec_length_malformed
movzbq (%rsi), %r11
incq %rsi
cmpq $28, %rcx
jne .Lfastdec_length_byte
cmpq $15, %r11
ja .Lfastdec_length_malformed
.Lfastdec_length_byte:
cmpq $128, %r11
jb .Lfastdec_length_last
subq $128, %r11
shlq %cl, %r11
orq %r11, %rax
addq $7, %rcx
jmp .Lfastdec_length_loop
.Lfastdec_length_last:
shlq %cl, %r11
orq %r11, %rax
.Lfastdec_length_success:
movq %rax, %r10
movq %rsi, %r11
subq %r8, %r11
movq $0, %rax
jmp .Lfastdec_block_enter
.Lfastdec_length_malformed:
movq $1, %rax
movq $0, %r10
movq $0, %r11
.Lfastdec_length_return:
movq %rax, 80(%rdi)
movq %r10, 88(%rdi)
movq %r11, 96(%rdi)
ret
.Lfastdec_block_body:
movq 104(%rdi), %rax
cmpq %r10, %rax
jb .Lfastdec_block_capacity
movq 96(%rdi), %r8
movq %r8, %r9
.Lfastdec_block_slow:
cmpq %rdx, %rsi
je .Lfastdec_block_end
movzbq (%rsi), %rax
incq %rsi
movq %rax, %r11
shrq $2, %r11
andq $3, %rax
cmpq $0, %rax
je .Lfastdec_block_literal
cmpq $1, %rax
je .Lfastdec_block_copy1
cmpq $2, %rax
je .Lfastdec_block_copy2
jmp .Lfastdec_block_copy4
.Lfastdec_block_literal:
cmpq $60, %r11
jb .Lfastdec_block_literal_ready
subq $59, %r11
movq %rdx, %rax
subq %rsi, %rax
cmpq %r11, %rax
jb .Lfastdec_block_malformed
cmpq $1, %r11
je .Lfastdec_block_literal1
cmpq $2, %r11
je .Lfastdec_block_literal2
cmpq $3, %r11
je .Lfastdec_block_literal3
movl (%rsi), %r11d
addq $4, %rsi
jmp .Lfastdec_block_literal_ready
.Lfastdec_block_literal1:
movzbq (%rsi), %r11
incq %rsi
jmp .Lfastdec_block_literal_ready
.Lfastdec_block_literal2:
movzwq (%rsi), %r11
addq $2, %rsi
jmp .Lfastdec_block_literal_ready
.Lfastdec_block_literal3:
movzwq (%rsi), %r11
movzbq 2(%rsi), %rax
shlq $16, %rax
orq %rax, %r11
addq $3, %rsi
.Lfastdec_block_literal_ready:
incq %r11
cmpq %r11, %r10
jb .Lfastdec_block_malformed
movq %rdx, %rax
subq %rsi, %rax
cmpq %r11, %rax
jb .Lfastdec_block_malformed
subq %r11, %r10
.Lfastdec_block_literal128:
cmpq $128, %r11
jb .Lfastdec_block_literal8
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
jmp .Lfastdec_block_literal128
.Lfastdec_block_literal8:
cmpq $16, %r11
jb .Lfastdec_block_literal_finish
movq (%rsi), %rax
movq %rax, (%r8)
addq $8, %rsi
addq $8, %r8
subq $8, %r11
jmp .Lfastdec_block_literal8
.Lfastdec_block_literal_tail:
cmpq $0, %r11
je .Lfastdec_block_loop
movzbq (%rsi), %rax
movb %al, (%r8)
incq %rsi
incq %r8
decq %r11
jmp .Lfastdec_block_literal_tail
.Lfastdec_block_copy1:
cmpq %rdx, %rsi
je .Lfastdec_block_malformed
movq %r11, %rcx
shrq $3, %rcx
shlq $8, %rcx
andq $7, %r11
addq $4, %r11
movzbq (%rsi), %rax
orq %rax, %rcx
incq %rsi
jmp .Lfastdec_block_copy_ready
.Lfastdec_block_copy2:
movq %rdx, %rax
subq %rsi, %rax
cmpq $2, %rax
jb .Lfastdec_block_malformed
movzwq (%rsi), %rcx
addq $2, %rsi
incq %r11
jmp .Lfastdec_block_copy_ready
.Lfastdec_block_copy4:
movq %rdx, %rax
subq %rsi, %rax
cmpq $4, %rax
jb .Lfastdec_block_malformed
movl (%rsi), %ecx
addq $4, %rsi
incq %r11
.Lfastdec_block_copy_ready:
cmpq $0, %rcx
je .Lfastdec_block_malformed
movq %r8, %rax
subq %r9, %rax
cmpq %rcx, %rax
jb .Lfastdec_block_malformed
cmpq %r11, %r10
jb .Lfastdec_block_malformed
subq %r11, %r10
cmpq $1, %rcx
je .Lfastdec_block_repeat
cmpq $8, %rcx
jb .Lfastdec_block_copy_small
jmp .Lfastdec_block_copy8
.Lfastdec_block_copy_small:
cmpq $8, %r11
jb .Lfastdec_block_copy_tail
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
.Lfastdec_block_copy_period:
addq %rax, %rcx
cmpq $8, %rcx
jb .Lfastdec_block_copy_period
.Lfastdec_block_copy8:
cmpq $16, %r11
jb .Lfastdec_block_copy_finish
movq %r8, %rax
subq %rcx, %rax
movq (%rax), %rax
movq %rax, (%r8)
addq $8, %r8
subq $8, %r11
jmp .Lfastdec_block_copy8
.Lfastdec_block_copy_tail:
cmpq $0, %r11
je .Lfastdec_block_loop
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
decq %r11
jmp .Lfastdec_block_copy_tail
.Lfastdec_block_repeat:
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
.Lfastdec_block_repeat8:
cmpq $8, %r11
jb .Lfastdec_block_repeat_tail
movq %rax, (%r8)
addq $8, %r8
subq $8, %r11
jmp .Lfastdec_block_repeat8
.Lfastdec_block_repeat_tail:
cmpq $0, %r11
je .Lfastdec_block_loop
movb %al, (%r8)
incq %r8
decq %r11
jmp .Lfastdec_block_repeat_tail
.Lfastdec_block_finished:
cmpq $0, %r10
jne .Lfastdec_block_rejected
movq %r8, %r10
subq %r9, %r10
movq 88(%rdi), %r11
movq $0, %rax
jmp .Lfastdec_length_return
.Lfastdec_block_rejected:
movq %r8, %r10
subq %r9, %r10
movq $0, %r11
movq $1, %rax
jmp .Lfastdec_length_return
.Lfastdec_block_capacity:
movq $0, %r10
movq $0, %r11
movq $2, %rax
jmp .Lfastdec_length_return
.Lfastdec_block_literal_finish:
cmpq $8, %r11
jb .Lfastdec_block_literal_finish4
movq (%rsi), %rax
movq %rax, (%r8)
addq %r11, %rsi
addq %r11, %r8
movq -8(%rsi), %rax
movq %rax, -8(%r8)
movq $0, %r11
jmp .Lfastdec_block_loop
.Lfastdec_block_literal_finish4:
cmpq $4, %r11
jb .Lfastdec_block_literal_finish2
movl (%rsi), %eax
movl %eax, (%r8)
addq %r11, %rsi
addq %r11, %r8
movl -4(%rsi), %eax
movl %eax, -4(%r8)
movq $0, %r11
jmp .Lfastdec_block_loop
.Lfastdec_block_copy_finish:
cmpq $8, %r11
jb .Lfastdec_block_copy_finish4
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
jmp .Lfastdec_block_loop
.Lfastdec_block_copy_finish4:
cmpq $4, %r11
jb .Lfastdec_block_copy_finish2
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
jmp .Lfastdec_block_loop
.Lfastdec_block_literal_finish2:
cmpq $2, %r11
jb .Lfastdec_block_literal_one
movzwq (%rsi), %rax
movw %ax, (%r8)
addq %r11, %rsi
addq %r11, %r8
movzwq -2(%rsi), %rax
movw %ax, -2(%r8)
movq $0, %r11
jmp .Lfastdec_block_loop
.Lfastdec_block_copy_finish2:
cmpq $2, %r11
jb .Lfastdec_block_copy_one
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
jmp .Lfastdec_block_loop
.Lfastdec_block_literal_one:
cmpq $0, %r11
je .Lfastdec_block_loop
movzbq (%rsi), %rax
movb %al, (%r8)
incq %rsi
incq %r8
movq $0, %r11
jmp .Lfastdec_block_loop
.Lfastdec_block_copy_one:
cmpq $0, %r11
je .Lfastdec_block_loop
movq %r8, %rax
subq %rcx, %rax
movzbq (%rax), %rax
movb %al, (%r8)
incq %r8
movq $0, %r11
jmp .Lfastdec_block_loop
.Lfastdec_block_enter:
movq %rbx, %xmm1
movq %r12, %xmm2
movq %r13, %xmm3
movq %r14, %xmm4
movq %r15, %xmm5
jmp .Lfastdec_block_body
.Lfastdec_block_end:
movq %xmm1, %rbx
movq %xmm2, %r12
movq %xmm3, %r13
movq %xmm4, %r14
movq %xmm5, %r15
jmp .Lfastdec_block_finished
.Lfastdec_block_malformed:
movq %xmm1, %rbx
movq %xmm2, %r12
movq %xmm3, %r13
movq %xmm4, %r14
movq %xmm5, %r15
jmp .Lfastdec_block_rejected
.Lfastdec_block_loop:
movq %rdx, %rax
subq %rsi, %rax
cmpq $80, %rax
jb .Lfastdec_block_slow
cmpq $80, %r10
jb .Lfastdec_block_slow
movzbq (%rsi), %rax
lea .Lfastdec_block_tags(%rip), %r15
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
jb .Lfastdec_block_near
movq %r8, %r15
subq %r9, %r15
cmpq %rcx, %r15
jb .Lfastdec_block_slow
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
jb .Lfastdec_block_advance
movdqu 32(%r15), %xmm0
movdqu %xmm0, 32(%r8)
movdqu 48(%r15), %xmm0
movdqu %xmm0, 48(%r8)
.Lfastdec_block_advance:
movq %r13, %rsi
addq %r11, %r8
subq %r11, %r10
jmp .Lfastdec_block_loop
.Lfastdec_block_near:
cmpq $1, %rcx
jne .Lfastdec_block_long
cmpq %r9, %r8
je .Lfastdec_block_slow
movzbq -1(%r8), %rax
movq $72340172838076673, %rcx
imulq %rcx, %rax
movq %rax, %xmm0
punpcklqdq %xmm0, %xmm0
movdqu %xmm0, (%r8)
movdqu %xmm0, 16(%r8)
movdqu %xmm0, 32(%r8)
movdqu %xmm0, 48(%r8)
jmp .Lfastdec_block_advance
.Lfastdec_block_long:
movzbq (%rsi), %rax
cmpq $240, %rax
jne .Lfastdec_block_slow
movq %rdx, %rax
subq %rsi, %rax
cmpq $288, %rax
jb .Lfastdec_block_slow
cmpq $288, %r10
jb .Lfastdec_block_slow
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
jb .Lfastdec_block_long_done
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
.Lfastdec_block_long_done:
addq %r11, %rsi
addq %r11, %r8
subq %r11, %r10
jmp .Lfastdec_block_loop
.Lfastdec_block_tags:
.byte 16, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 255, 0, 0, 0, 0, 0, 1, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 255, 0, 0, 0, 0, 0, 2, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 3, 0, 0, 0, 0, 0, 0, 0, 6, 0, 255, 0, 0, 0, 0, 0, 3, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 255, 0, 0, 0, 0, 0, 4, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 5, 0, 0, 0, 0, 0, 0, 0, 8, 0, 255, 0, 0, 0, 0, 0, 5, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 6, 0, 0, 0, 0, 0, 0, 0, 9, 0, 255, 0, 0, 0, 0, 0, 6, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 7, 0, 0, 0, 0, 0, 0, 0, 10, 0, 255, 0, 0, 0, 0, 0, 7, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 8, 0, 0, 0, 0, 0, 0, 0, 11, 0, 255, 0, 0, 0, 0, 0, 8, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 9, 0, 0, 0, 0, 0, 0, 1, 4, 0, 255, 0, 0, 0, 0, 0, 9, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 10, 0, 0, 0, 0, 0, 0, 1, 5, 0, 255, 0, 0, 0, 0, 0, 10, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 11, 0, 0, 0, 0, 0, 0, 1, 6, 0, 255, 0, 0, 0, 0, 0, 11, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 12, 0, 0, 0, 0, 0, 0, 1, 7, 0, 255, 0, 0, 0, 0, 0, 12, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 13, 0, 0, 0, 0, 0, 0, 1, 8, 0, 255, 0, 0, 0, 0, 0, 13, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 14, 0, 0, 0, 0, 0, 0, 1, 9, 0, 255, 0, 0, 0, 0, 0, 14, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 15, 0, 0, 0, 0, 0, 0, 1, 10, 0, 255, 0, 0, 0, 0, 0, 15, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0, 0, 0, 0, 0, 1, 11, 0, 255, 0, 0, 0, 0, 0, 16, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 17, 0, 0, 0, 0, 0, 0, 2, 4, 0, 255, 0, 0, 0, 0, 0, 17, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 18, 0, 0, 0, 0, 0, 0, 2, 5, 0, 255, 0, 0, 0, 0, 0, 18, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 19, 0, 0, 0, 0, 0, 0, 2, 6, 0, 255, 0, 0, 0, 0, 0, 19, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 20, 0, 0, 0, 0, 0, 0, 2, 7, 0, 255, 0, 0, 0, 0, 0, 20, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 21, 0, 0, 0, 0, 0, 0, 2, 8, 0, 255, 0, 0, 0, 0, 0, 21, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 22, 0, 0, 0, 0, 0, 0, 2, 9, 0, 255, 0, 0, 0, 0, 0, 22, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 23, 0, 0, 0, 0, 0, 0, 2, 10, 0, 255, 0, 0, 0, 0, 0, 23, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 24, 0, 0, 0, 0, 0, 0, 2, 11, 0, 255, 0, 0, 0, 0, 0, 24, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 25, 0, 0, 0, 0, 0, 0, 3, 4, 0, 255, 0, 0, 0, 0, 0, 25, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 26, 0, 0, 0, 0, 0, 0, 3, 5, 0, 255, 0, 0, 0, 0, 0, 26, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 27, 0, 0, 0, 0, 0, 0, 3, 6, 0, 255, 0, 0, 0, 0, 0, 27, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 28, 0, 0, 0, 0, 0, 0, 3, 7, 0, 255, 0, 0, 0, 0, 0, 28, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 29, 0, 0, 0, 0, 0, 0, 3, 8, 0, 255, 0, 0, 0, 0, 0, 29, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 30, 0, 0, 0, 0, 0, 0, 3, 9, 0, 255, 0, 0, 0, 0, 0, 30, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 31, 0, 0, 0, 0, 0, 0, 3, 10, 0, 255, 0, 0, 0, 0, 0, 31, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 0, 0, 0, 0, 0, 3, 11, 0, 255, 0, 0, 0, 0, 0, 32, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 33, 0, 0, 0, 0, 0, 0, 4, 4, 0, 255, 0, 0, 0, 0, 0, 33, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 34, 0, 0, 0, 0, 0, 0, 4, 5, 0, 255, 0, 0, 0, 0, 0, 34, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 35, 0, 0, 0, 0, 0, 0, 4, 6, 0, 255, 0, 0, 0, 0, 0, 35, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 36, 0, 0, 0, 0, 0, 0, 4, 7, 0, 255, 0, 0, 0, 0, 0, 36, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 37, 0, 0, 0, 0, 0, 0, 4, 8, 0, 255, 0, 0, 0, 0, 0, 37, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 38, 0, 0, 0, 0, 0, 0, 4, 9, 0, 255, 0, 0, 0, 0, 0, 38, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 39, 0, 0, 0, 0, 0, 0, 4, 10, 0, 255, 0, 0, 0, 0, 0, 39, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 40, 0, 0, 0, 0, 0, 0, 4, 11, 0, 255, 0, 0, 0, 0, 0, 40, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 41, 0, 0, 0, 0, 0, 0, 5, 4, 0, 255, 0, 0, 0, 0, 0, 41, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 42, 0, 0, 0, 0, 0, 0, 5, 5, 0, 255, 0, 0, 0, 0, 0, 42, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 43, 0, 0, 0, 0, 0, 0, 5, 6, 0, 255, 0, 0, 0, 0, 0, 43, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 44, 0, 0, 0, 0, 0, 0, 5, 7, 0, 255, 0, 0, 0, 0, 0, 44, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 45, 0, 0, 0, 0, 0, 0, 5, 8, 0, 255, 0, 0, 0, 0, 0, 45, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 46, 0, 0, 0, 0, 0, 0, 5, 9, 0, 255, 0, 0, 0, 0, 0, 46, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 47, 0, 0, 0, 0, 0, 0, 5, 10, 0, 255, 0, 0, 0, 0, 0, 47, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 48, 0, 0, 0, 0, 0, 0, 5, 11, 0, 255, 0, 0, 0, 0, 0, 48, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 49, 0, 0, 0, 0, 0, 0, 6, 4, 0, 255, 0, 0, 0, 0, 0, 49, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 50, 0, 0, 0, 0, 0, 0, 6, 5, 0, 255, 0, 0, 0, 0, 0, 50, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 51, 0, 0, 0, 0, 0, 0, 6, 6, 0, 255, 0, 0, 0, 0, 0, 51, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 52, 0, 0, 0, 0, 0, 0, 6, 7, 0, 255, 0, 0, 0, 0, 0, 52, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 53, 0, 0, 0, 0, 0, 0, 6, 8, 0, 255, 0, 0, 0, 0, 0, 53, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 54, 0, 0, 0, 0, 0, 0, 6, 9, 0, 255, 0, 0, 0, 0, 0, 54, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 55, 0, 0, 0, 0, 0, 0, 6, 10, 0, 255, 0, 0, 0, 0, 0, 55, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 56, 0, 0, 0, 0, 0, 0, 6, 11, 0, 255, 0, 0, 0, 0, 0, 56, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 57, 0, 0, 0, 0, 0, 0, 7, 4, 0, 255, 0, 0, 0, 0, 0, 57, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 58, 0, 0, 0, 0, 0, 0, 7, 5, 0, 255, 0, 0, 0, 0, 0, 58, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 59, 0, 0, 0, 0, 0, 0, 7, 6, 0, 255, 0, 0, 0, 0, 0, 59, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 60, 0, 0, 0, 0, 0, 0, 7, 7, 0, 255, 0, 0, 0, 0, 0, 60, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 255, 0, 0, 0, 0, 0, 61, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 255, 0, 0, 0, 0, 0, 62, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 255, 0, 0, 0, 0, 0, 63, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 11, 0, 255, 0, 0, 0, 0, 0, 64, 0, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
.size prototype_fast_decode, .-prototype_fast_decode
.section .note.GNU-stack,"",@progbits
