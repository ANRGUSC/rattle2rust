.section .boot,"ax"
.global _start
_start:
 lw a0,8(sp)
 la sp,stack_top
 call run
 unimp

# All service trampolines preserve the original hardware argument layout.
.section .text.enter_service,"ax"
.global enter_service, __atomic_load_1, _Unwind_Resume
enter_service:
 addi sp,sp,-48
 sw ra,12(sp)
 sw a0,16(sp)
 sw a1,20(sp)
 sw a2,24(sp)
 sw a3,28(sp)
 sw a4,32(sp)
 sw a5,36(sp)
 sw a6,40(sp)
 sw a7,44(sp)
 mv a0,t0
 addi a1,sp,16
 call service
 lw ra,12(sp)
 addi sp,sp,48
 ret
__atomic_load_1:
 lbu a0,0(a0)
 ret
_Unwind_Resume:
 unimp
