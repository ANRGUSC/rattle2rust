#![no_std]
#![no_main]
use core::arch::{asm, global_asm};
use core::panic::PanicInfo;

global_asm!(".section .text.entry,\"ax\"; .global _start; _start: li sp, 0x3fcc0000; call firmware_main; 1: wfi; j 1b");
unsafe extern "C" { fn energy_step(total:u64,left:u32,right:u32,millis:u32)->u64; }
include!("readings.rs");
fn uart(b:u8) { unsafe { core::ptr::write_volatile(0x6000_0000 as *mut u32, b as u32) } }
fn hex(word:u32) {
    for shift in (0..8).rev() {
        let n = ((word >> (4 * shift)) & 15) as u8;
        uart(if n < 10 { b'0' + n } else { b'a' + n - 10 });
    }
}
fn report(total:u64) {
    for &b in b"ENERGY " { uart(b); }
    hex((total >> 32) as u32);
    hex(total as u32);
    uart(b'\n');
}
#[unsafe(no_mangle)]
extern "C" fn firmware_main() -> ! {
    let mut total = START;
    for &(left,right,millis) in READINGS {
        total = unsafe { energy_step(total,left,right,millis) };
        report(total);
    }
    for &b in b"END\n" { uart(b); }
    stop()
}
fn stop()->! { loop { unsafe { asm!("wfi") } } }
#[panic_handler]
fn panic(_: &PanicInfo)->! { stop() }
