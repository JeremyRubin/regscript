/* SPDX-License-Identifier: BSD-3-Clause */
/* RV64IM / LP64. The four one-word entries keep the verifier's existing
 * call targets. The allocator slots between entries and bodies stay external. */
    .section .rs_memory.entries,"ax",@progbits
    .globl memcpy, memset, memmove, memcmp
    .type memcpy,@function
    .type memset,@function
    .type memmove,@function
    .type memcmp,@function
memcpy:  j .Lmove
memset:  j .Lfill
memmove: j .Lmove
memcmp:  j .Lcompare

    .section .rs_memory.bodies,"ax",@progbits
/* Both copy functions preserve a0. Moving toward higher addresses
 * requires reading the high end first when the ranges overlap. */
.Lmove:
    beqz a2, .Ldone
    bgeu a0, a1, .Lback
    li t0, 0
.Lforward:
    add t1, a1, t0
    add t2, a0, t0
    lbu t1, 0(t1)
    sb t1, 0(t2)
    addi t0, t0, 1
    bltu t0, a2, .Lforward
.Ldone:
    ret
.Lback:
    mv t0, a2
.Lreverse:
    addi t0, t0, -1
    add t1, a1, t0
    add t2, a0, t0
    lbu t1, 0(t1)
    sb t1, 0(t2)
    bnez t0, .Lreverse
    ret

.Lfill:
    mv t0, a0
    beqz a2, .Lfilled
.Lstore:
    sb a1, 0(t0)
    addi t0, t0, 1
    addi a2, a2, -1
    bnez a2, .Lstore
.Lfilled:
    ret

/* Subtract the first unequal pair as unsigned bytes. The difference
 * is in [-255, 255], already sign extended to the full register. */
.Lcompare:
    beqz a2, .Lequal
.Lread:
    lbu t0, 0(a0)
    lbu t1, 0(a1)
    bne t0, t1, .Ldifferent
    addi a0, a0, 1
    addi a1, a1, 1
    addi a2, a2, -1
    bnez a2, .Lread
.Lequal:
    li a0, 0
    ret
.Ldifferent:
    sub a0, t0, t1
    ret
