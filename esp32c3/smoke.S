.section .text.start,"ax"
.globl _start
_start:
    call rattle_self_test
    li a7, 93
    ecall
