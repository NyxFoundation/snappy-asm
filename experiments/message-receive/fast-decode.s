# Unproved prototype: the proved block decoder with a fast path per tag in front.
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
jmp .Lfastdec_block_body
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
movq %rbx, %xmm1
movq %r12, %xmm2
movq %r13, %xmm3
movq %r14, %xmm4
movq %r15, %xmm5
movq %rbp, %xmm6
leaq .Lfast_table(%rip), %rbp
jmp .Lfastdec_block_loop
.Lslow:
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
.Lfastdec_block_end:
cmpq $0, %r10
jne .Lfastdec_block_malformed
movq %xmm1, %rbx
movq %xmm2, %r12
movq %xmm3, %r13
movq %xmm4, %r14
movq %xmm5, %r15
movq %xmm6, %rbp
movq %r8, %r10
subq %r9, %r10
movq 88(%rdi), %r11
movq $0, %rax
jmp .Lfastdec_length_return
.Lfastdec_block_malformed:
movq %xmm1, %rbx
movq %xmm2, %r12
movq %xmm3, %r13
movq %xmm4, %r14
movq %xmm5, %r15
movq %xmm6, %rbp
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
.Lfastdec_block_loop:
movq %rdx, %rax
subq %rsi, %rax
cmpq $80, %rax
jb .Lslow
cmpq $80, %r10
jb .Lslow
movzbq (%rsi), %rax
movq (%rbp,%rax,8), %r11
movl 1(%rsi), %ecx
movq %rax, %rbx
andq $3, %rbx
shrq $2, %rax
leaq 2(%rsi,%rax), %r12
leaq 1(%rsi,%rbx), %r13
leaq 1(%rsi), %r14
movq %r11, %r15
shrq $32, %r15
andq %r15, %rcx
movzwq %r11w, %r15
addq %r15, %rcx
shrq $16, %r11
movzbq %r11b, %r11
cmpq $16, %rcx
jb .Lnear
movq %r8, %r15
subq %r9, %r15
cmpq %rcx, %r15
jb .Lslow
movq %r8, %r15
subq %rcx, %r15
testq %rbx, %rbx
cmovzq %r14, %r15
cmovzq %r12, %r13
movdqu (%r15), %xmm0
movdqu %xmm0, (%r8)
movdqu 16(%r15), %xmm0
movdqu %xmm0, 16(%r8)
cmpq $33, %r11
jb .Lfast_done
movdqu 32(%r15), %xmm0
movdqu %xmm0, 32(%r8)
movdqu 48(%r15), %xmm0
movdqu %xmm0, 48(%r8)
.Lfast_done:
movq %r13, %rsi
addq %r11, %r8
subq %r11, %r10
jmp .Lfastdec_block_loop
.Lnear:
testq %rcx, %rcx
je .Llong
movq %r8, %r15
subq %r9, %r15
cmpq %rcx, %r15
jb .Lslow
cmpq $1, %rcx
je .Lrep
jmp .Lslow
.Lrep:
movzbq -1(%r8), %rax
movq %rax, %xmm0
punpcklbw %xmm0, %xmm0
punpcklwd %xmm0, %xmm0
pshufd $0, %xmm0, %xmm0
movdqu %xmm0, (%r8)
movdqu %xmm0, 16(%r8)
movdqu %xmm0, 32(%r8)
movdqu %xmm0, 48(%r8)
jmp .Lfast_done
.Llong:
testq %rbx, %rbx
jne .Lslow
cmpq $60, %rax
jne .Lslow
movq %rdx, %rax
subq %rsi, %rax
cmpq $288, %rax
jb .Lslow
cmpq $288, %r10
jb .Lslow
movzbq 1(%rsi), %r11
incq %r11
addq $2, %rsi
subq %r11, %r10
movq %r8, %rcx
movq %rsi, %rax
addq %r11, %rsi
addq %r11, %r8
.Llit:
movdqu 0(%rax), %xmm0
movdqu %xmm0, 0(%rcx)
movdqu 16(%rax), %xmm0
movdqu %xmm0, 16(%rcx)
movdqu 32(%rax), %xmm0
movdqu %xmm0, 32(%rcx)
movdqu 48(%rax), %xmm0
movdqu %xmm0, 48(%rcx)
addq $64, %rax
addq $64, %rcx
cmpq $65, %r11
leaq -64(%r11), %r11
jae .Llit
jmp .Lfastdec_block_loop
.p2align 4
.Lfast_table:
.quad 65552
.quad 1095216922624
.quad 281470681808896
.quad 0
.quad 131088
.quad 1095216988160
.quad 281470681874432
.quad 0
.quad 196624
.quad 1095217053696
.quad 281470681939968
.quad 0
.quad 262160
.quad 1095217119232
.quad 281470682005504
.quad 0
.quad 327696
.quad 1095217184768
.quad 281470682071040
.quad 0
.quad 393232
.quad 1095217250304
.quad 281470682136576
.quad 0
.quad 458768
.quad 1095217315840
.quad 281470682202112
.quad 0
.quad 524304
.quad 1095217381376
.quad 281470682267648
.quad 0
.quad 589840
.quad 1095216922880
.quad 281470682333184
.quad 0
.quad 655376
.quad 1095216988416
.quad 281470682398720
.quad 0
.quad 720912
.quad 1095217053952
.quad 281470682464256
.quad 0
.quad 786448
.quad 1095217119488
.quad 281470682529792
.quad 0
.quad 851984
.quad 1095217185024
.quad 281470682595328
.quad 0
.quad 917520
.quad 1095217250560
.quad 281470682660864
.quad 0
.quad 983056
.quad 1095217316096
.quad 281470682726400
.quad 0
.quad 1048592
.quad 1095217381632
.quad 281470682791936
.quad 0
.quad 1114128
.quad 1095216923136
.quad 281470682857472
.quad 0
.quad 1179664
.quad 1095216988672
.quad 281470682923008
.quad 0
.quad 1245200
.quad 1095217054208
.quad 281470682988544
.quad 0
.quad 1310736
.quad 1095217119744
.quad 281470683054080
.quad 0
.quad 1376272
.quad 1095217185280
.quad 281470683119616
.quad 0
.quad 1441808
.quad 1095217250816
.quad 281470683185152
.quad 0
.quad 1507344
.quad 1095217316352
.quad 281470683250688
.quad 0
.quad 1572880
.quad 1095217381888
.quad 281470683316224
.quad 0
.quad 1638416
.quad 1095216923392
.quad 281470683381760
.quad 0
.quad 1703952
.quad 1095216988928
.quad 281470683447296
.quad 0
.quad 1769488
.quad 1095217054464
.quad 281470683512832
.quad 0
.quad 1835024
.quad 1095217120000
.quad 281470683578368
.quad 0
.quad 1900560
.quad 1095217185536
.quad 281470683643904
.quad 0
.quad 1966096
.quad 1095217251072
.quad 281470683709440
.quad 0
.quad 2031632
.quad 1095217316608
.quad 281470683774976
.quad 0
.quad 2097168
.quad 1095217382144
.quad 281470683840512
.quad 0
.quad 2162704
.quad 1095216923648
.quad 281470683906048
.quad 0
.quad 2228240
.quad 1095216989184
.quad 281470683971584
.quad 0
.quad 2293776
.quad 1095217054720
.quad 281470684037120
.quad 0
.quad 2359312
.quad 1095217120256
.quad 281470684102656
.quad 0
.quad 2424848
.quad 1095217185792
.quad 281470684168192
.quad 0
.quad 2490384
.quad 1095217251328
.quad 281470684233728
.quad 0
.quad 2555920
.quad 1095217316864
.quad 281470684299264
.quad 0
.quad 2621456
.quad 1095217382400
.quad 281470684364800
.quad 0
.quad 2686992
.quad 1095216923904
.quad 281470684430336
.quad 0
.quad 2752528
.quad 1095216989440
.quad 281470684495872
.quad 0
.quad 2818064
.quad 1095217054976
.quad 281470684561408
.quad 0
.quad 2883600
.quad 1095217120512
.quad 281470684626944
.quad 0
.quad 2949136
.quad 1095217186048
.quad 281470684692480
.quad 0
.quad 3014672
.quad 1095217251584
.quad 281470684758016
.quad 0
.quad 3080208
.quad 1095217317120
.quad 281470684823552
.quad 0
.quad 3145744
.quad 1095217382656
.quad 281470684889088
.quad 0
.quad 3211280
.quad 1095216924160
.quad 281470684954624
.quad 0
.quad 3276816
.quad 1095216989696
.quad 281470685020160
.quad 0
.quad 3342352
.quad 1095217055232
.quad 281470685085696
.quad 0
.quad 3407888
.quad 1095217120768
.quad 281470685151232
.quad 0
.quad 3473424
.quad 1095217186304
.quad 281470685216768
.quad 0
.quad 3538960
.quad 1095217251840
.quad 281470685282304
.quad 0
.quad 3604496
.quad 1095217317376
.quad 281470685347840
.quad 0
.quad 3670032
.quad 1095217382912
.quad 281470685413376
.quad 0
.quad 3735568
.quad 1095216924416
.quad 281470685478912
.quad 0
.quad 3801104
.quad 1095216989952
.quad 281470685544448
.quad 0
.quad 3866640
.quad 1095217055488
.quad 281470685609984
.quad 0
.quad 3932176
.quad 1095217121024
.quad 281470685675520
.quad 0
.quad 0
.quad 1095217186560
.quad 281470685741056
.quad 0
.quad 0
.quad 1095217252096
.quad 281470685806592
.quad 0
.quad 0
.quad 1095217317632
.quad 281470685872128
.quad 0
.quad 0
.quad 1095217383168
.quad 281470685937664
.quad 0
.size prototype_fast_decode, .-prototype_fast_decode
.section .note.GNU-stack,"",@progbits
