// The status count in UART0 STATUS bits 25:16 includes queued data bytes.
// This lab image assumes the default 128-byte allocation and a sole producer.
global_asm!(r#"
    .section .text.uart_send,"ax"
    .option push
    .option norvc
    .globl uart_send
    .type uart_send,@function
uart_send:
    lui t0, 0x60000
    addi t2, zero, 128
2:  lw t1, 28(t0)
    srli t1, t1, 16
    andi t1, t1, 1023
    bgeu t1, t2, 2b
    fence iorw, iorw
    sw a0, 0(t0)
    fence iorw, iorw
    ret
    .size uart_send, . - uart_send
    .option pop
"#);

unsafe extern "C" {
    fn uart_send(byte: u32);
}

fn uart(byte: u8) {
    unsafe { uart_send(u32::from(byte)) }
}
