#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::panic::PanicInfo;
global_asm!(".section .text.entry,\"ax\"; .global _start; _start: li sp, 0x3fcc0000; call firmware_main; 1: wfi; j 1b");
unsafe extern "C" {
    fn energy_step(total:u64,left:u32,right:u32,millis:u32)->u64;
}
const FIFO: *mut u32 = 0x6000_0000 as *mut u32;
const STATUS: *const u32 = 0x6000_001c as *const u32;
fn status()->u32 { unsafe { core::ptr::read_volatile(STATUS) } }
fn recv()->u8 {
    while status() & 0x3ff == 0 {}
    unsafe { core::ptr::read_volatile(FIFO) as u8 }
}
fn send(b:u8) {
    while (status() >> 16) & 0x3ff >= 64 {}
    unsafe { core::ptr::write_volatile(FIFO,b as u32) }
}
fn msg(s:&[u8]) { for &b in s { send(b); } }
fn hex(word:u32) {
    for shift in (0..8).rev() {
        let n = ((word >> (4 * shift)) & 15) as u8;
        send(if n < 10 { b'0' + n } else { b'a' + n - 10 });
    }
}
fn report(total:u64) {
    msg(b"ENERGY "); hex((total>>32) as u32); hex(total as u32); send(b'\n');
}
fn nibble(b:u8)->Option<u32> {
    match b {
        b'0'..=b'9' => Some((b-b'0') as u32),
        b'a'..=b'f' => Some((b-b'a'+10) as u32),
        _ => None
    }
}
// Frames consist of exactly 24 lowercase hex digits, followed by LF.
// A malformed frame is discarded through its newline; no stale fields survive.
#[unsafe(no_mangle)]
extern "C" fn firmware_main()->! {
    let mut total=0u64;
    msg(b"READY\n");
    loop {
        let mut words=[0u32;3];
        let mut count=0usize;
        let mut bad=false;
        loop {
            let b=recv();
            if b==b'\n' { break; }
            if count>=24 { bad=true; continue; }
            if let Some(n)=nibble(b) {
                let i=count/8;
                words[i]=(words[i]<<4)|n;
            } else { bad=true; }
            count+=1;
        }
        if bad || count!=24 { msg(b"ERR\n"); continue; }
        total=unsafe { energy_step(total, words[0],words[1],words[2]) };
        report(total);
    }
}
#[panic_handler]
fn panic(_: &PanicInfo)->! { loop { unsafe { asm!("wfi") } } }
