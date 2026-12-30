.text
.globl nyx_snappy_test_abi
.type nyx_snappy_test_abi, @function
nyx_snappy_test_abi:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rsp, 8(%rsp)
    stmxcsr 16(%rsp)
    fnstcw 20(%rsp)
    movq $101, %rbx
    movq $202, %rbp
    movq $303, %r12
    movq $404, %r13
    movq $505, %r14
    movq $606, %r15
    call *%rsi
    pushfq
    popq %rdx
    testq $1024, %rdx
    jnz .Lsnappy_abi_fail
    cmpq %rsp, 8(%rsp)
    jne .Lsnappy_abi_fail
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
    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size nyx_snappy_test_abi, .-nyx_snappy_test_abi
.section .note.GNU-stack,"",@progbits
