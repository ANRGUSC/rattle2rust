#![no_std]
#![no_main]
// Linux user-mode comparison driver. The library cannot issue syscalls.
use core::arch::{asm, global_asm};
global_asm!(".globl _start", "_start:", "call run");
fn quit(code: usize) -> ! {
    unsafe { asm!("ecall",in("a0") code,in("a7") 93usize,options(noreturn)) }
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    quit(11)
}
fn reject(_: u32, _: u32, _: u32) -> u32 {
    quit(12)
}
fn input(s: &mut [u32]) {
    let mut at = 0;
    while at < s.len() * 4 {
        let mut count = 0usize;
        unsafe {
            asm!("ecall",inlateout("a0") count,in("a1") s.as_mut_ptr() as usize+at,in("a2") s.len()*4-at,in("a7") 63usize)
        }
        if count == 0 || count > s.len() * 4 - at {
            quit(13)
        }
        at += count
    }
}
fn output(s: &[u32]) {
    let mut at = 0;
    while at < s.len() * 4 {
        let mut count = 1usize;
        unsafe {
            asm!("ecall",inlateout("a0") count,in("a1") s.as_ptr() as usize+at,in("a2") s.len()*4-at,in("a7") 64usize)
        }
        if count == 0 || count > s.len() * 4 - at {
            quit(14)
        }
        at += count
    }
}
#[no_mangle]
pub extern "C" fn run() -> ! {
    let mut s = [0u32; 33 + 131072];
    let mut code = [0u32; 32768];
    let mut header = [0u32; 2];
    input(&mut header);
    let len = header[0] as usize;
    input(&mut code[..2 * len]);
    input(&mut s);
    for _ in 0..header[1] {
        let pc = s[32] as usize;
        if pc < 65536 || pc >= 65536 + 4 * len || pc % 4 != 0 {
            quit(15)
        }
        let i = (pc - 65536) / 2;
        program::program(&mut s, code[i], code[i + 1], reject);
        output(&s[..33]);
    }
    output(&s[33 + 32768..]);
    quit(0)
}
