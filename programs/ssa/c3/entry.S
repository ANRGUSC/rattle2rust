.section .selector,"a"
.global selector
selector: .asciz "c0"
.section .boot.ram,"ax"
.global ram_start
ram_start:
  la sp,stack_top
  la a0,bss_begin
  la a1,ram_end
1:
  bgeu a0,a1,2f
  sw zero,0(a0)
  addi a0,a0,4
  j 1b
2:
  la a0,selector
  call run
  unimp
