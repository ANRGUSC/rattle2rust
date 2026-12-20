.section .imports,"ax"
.global memcpy,memmove,memset,strlen
memmove:
 bgeu a1,a0,memcpy
 mv t0,a2
1:
 beqz t0,2f
 addi t0,t0,-1
 add t1,a1,t0
 lbu t2,0(t1)
 add t1,a0,t0
 sb t2,0(t1)
 j 1b
2: ret
memcpy:
 mv t0,a0
1:
 beqz a2,2f
 lbu t1,0(a1)
 sb t1,0(t0)
 addi t0,t0,1
 addi a1,a1,1
 addi a2,a2,-1
 j 1b
2: ret
memset:
 mv t0,a0
1:
 beqz a2,2f
 sb a1,0(t0)
 addi t0,t0,1
 addi a2,a2,-1
 j 1b
2: ret
strlen:
 mv t0,a0
1:
 lbu t1,0(t0)
 beqz t1,2f
 addi t0,t0,1
 j 1b
2:
 sub a0,t0,a0
 ret
.global empty_callback
empty_callback:
 li a0,0
 ret
.section .rodata,"a"
.balign 4
.global empty_vtable
empty_vtable:
.rept 32
.word empty_callback
.endr
