#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::panic::PanicInfo;

global_asm!(".section .text.entry,\"ax\"; .global _start; _start: li sp, 0x3fcc0000; call firmware_main; 1: wfi; j 1b");

unsafe extern "C" {
    fn lower_row(row: u32, is_high: bool) -> u32;
}

const INSTS: u32 = 1 << 21;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn guarded_pair_row(same_address: bool, row: u32, is_high: bool) -> u32 {
    if same_address && row < INSTS {
        unsafe { lower_row(row, is_high) }
    } else {
        u32::MAX
    }
}

fn ch(byte: u8) {
    unsafe { core::ptr::write_volatile(0x6000_0000usize as *mut u32, byte as u32) }
}

fn hex(word: u32) {
    for shift in (0..8).rev() {
        let nibble = (word >> (4 * shift)) as u8 & 15;
        ch(if nibble < 10 { b'0' + nibble } else { b'a' + nibble - 10 });
    }
}

#[unsafe(no_mangle)]
extern "C" fn firmware_main() -> ! {
    for (same, row, high) in [
        (true, 0, false), (true, 0, true), (true, 1, true),
        (true, INSTS - 1, false), (true, INSTS - 1, true),
        (true, INSTS, true), (false, 1, false),
        (true, u32::MAX, true),
    ] {
        for b in b"R2R " { ch(*b); }
        hex(guarded_pair_row(same, row, high));
        ch(b'\r'); ch(b'\n');
    }
    stop()
}

fn stop() -> ! { loop { unsafe { asm!("wfi") } } }

#[panic_handler]
fn panic(_: &PanicInfo) -> ! { stop() }
