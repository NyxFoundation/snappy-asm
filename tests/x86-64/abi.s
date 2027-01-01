.text
# nyx_snappy_test_abi_stack(context, entry, n) calls the entry and returns what it returns, or -1
# when a saved register, rsp, the direction flag or a floating-point control word has changed, or
# one of the 512 bytes behind the n that the entry may use below its return address.
# nyx_snappy_test_abi(context, entry) is the same for entries that may use none.
.globl nyx_snappy_test_abi
.type nyx_snappy_test_abi, @function
nyx_snappy_test_abi:
    xorl %edx, %edx
.globl nyx_snappy_test_abi_stack
.type nyx_snappy_test_abi_stack, @function
nyx_snappy_test_abi_stack:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $40, %rsp
    movq %rsp, 8(%rsp)
    stmxcsr 16(%rsp)
    fnstcw 20(%rsp)
    movq $101, %rbx
    movq $202, %rbp
    movq $303, %r12
    movq $404, %r13
    movq $505, %r14
    movq $606, %r15
    leaq -520(%rsp), %r8
    subq %rdx, %r8
    movq %r8, 24(%rsp)
    movabsq $0x5a5a5a5a5a5a5a5a, %r9
    xorl %ecx, %ecx
.Lsnappy_abi_fill:
    movq %r9, (%r8,%rcx,8)
    incq %rcx
    cmpq $64, %rcx
    jne .Lsnappy_abi_fill
    call *%rsi
    cmpq %rsp, 8(%rsp)
    jne .Lsnappy_abi_fail
    movq 24(%rsp), %r8
    movabsq $0x5a5a5a5a5a5a5a5a, %r9
    xorl %ecx, %ecx
.Lsnappy_abi_look:
    cmpq %r9, (%r8,%rcx,8)
    jne .Lsnappy_abi_fail
    incq %rcx
    cmpq $64, %rcx
    jne .Lsnappy_abi_look
    pushfq
    popq %rdx
    testq $1024, %rdx
    jnz .Lsnappy_abi_fail
    stmxcsr 0(%rsp)
    fnstcw 4(%rsp)
    movl 0(%rsp), %edx
    cmpl %edx, 16(%rsp)
    jne .Lsnappy_abi_fail
    movw 4(%rsp), %dx
    cmpw %dx, 20(%rsp)
    jne .Lsnappy_abi_fail
    cmpq $101, %rbx
    jne .Lsnappy_abi_fail
    cmpq $202, %rbp
    jne .Lsnappy_abi_fail
    cmpq $303, %r12
    jne .Lsnappy_abi_fail
    cmpq $404, %r13
    jne .Lsnappy_abi_fail
    cmpq $505, %r14
    jne .Lsnappy_abi_fail
    cmpq $606, %r15
    jne .Lsnappy_abi_fail
    jmp .Lsnappy_abi_return
.Lsnappy_abi_fail:
    movq $-1, %rax
.Lsnappy_abi_return:
    addq $40, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size nyx_snappy_test_abi, .-nyx_snappy_test_abi
.size nyx_snappy_test_abi_stack, .-nyx_snappy_test_abi_stack
.section .note.GNU-stack,"",@progbits
