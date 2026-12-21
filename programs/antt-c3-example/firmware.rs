#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::panic::PanicInfo;

global_asm!(".section .text.entry,\"ax\"; .global _start; _start: li sp, 0x3fcc0000; call firmware_main; 1: wfi; j 1b");

unsafe extern "C" {
    fn r2r_weighted(left: u32, right: u32, count: u32) -> u32;
    fn r2r_advance(total: u32, amount: u32) -> u32;
}

// The runner generates the test stream, including boundary cases.
include!("readings.rs");

fn uart(byte: u8) {
    unsafe { core::ptr::write_volatile(0x6000_0000usize as *mut u32, byte as u32) }
}

fn print_word(word: u32) {
    for shift in (0..8).rev() {
        let n = ((word >> (4 * shift)) & 15) as u8;
        uart(if n < 10 { b'0' + n } else { b'a' + n - 10 });
    }
}

#[unsafe(no_mangle)]
extern "C" fn firmware_main() -> ! {
    let mut total = START;
    for &(left, right, count) in READINGS {
        total = unsafe { r2r_advance(total, r2r_weighted(left, right, count)) };
        for &b in b"SUM " { uart(b); }
        print_word(total);
        uart(b'\n');
    }
    for &b in b"END\n" { uart(b); }
    stop()
}

fn stop() -> ! { loop { unsafe { asm!("wfi") } } }

#[panic_handler]
fn panic(_: &PanicInfo) -> ! { stop() }
