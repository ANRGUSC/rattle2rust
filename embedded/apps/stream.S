// Linux RV32 user-mode stream driver. Input: two little endian words per
// record (register snapshot, sample). Output: next state after each record.
.text
.global _start
_start:
  addi sp,sp,-16
  li s0,0
record:
  li s1,0
read_more:
  li a0,0
  add a1,sp,s1
  li a2,8
  sub a2,a2,s1
  li a7,63
  ecall
  bltz a0,failed
  beqz a0,eof
  add s1,s1,a0
  li t0,8
  bltu s1,t0,read_more
  lw a0,0(sp)
  call READER
  mv a2,a0
  mv a0,s0
  lw a1,4(sp)
  call STEP
  mv s0,a0
  sw a0,8(sp)
  li s1,0
write_more:
  li a0,1
  addi a1,sp,8
  add a1,a1,s1
  li a2,4
  sub a2,a2,s1
  li a7,64
  ecall
  blez a0,failed
  add s1,s1,a0
  li t0,4
  bltu s1,t0,write_more
  j record
failed:
  li a0,1
  j exit
eof:
  snez a0,s1
  slli a0,a0,1
exit:
  li a7,93
  ecall
