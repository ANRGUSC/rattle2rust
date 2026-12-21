#![no_std]
#![no_main]
#![allow(unused, non_camel_case_types)]

use core::alloc::{GlobalAlloc, Layout};
use core::arch::{asm, global_asm};
use core::ptr::{addr_of_mut, read_volatile, write_volatile};

include!("compat.rs");
include!("codec.rs");
include!("config.rs");

fn uart(b: u8) {
    unsafe {
        if C3 {
            write_volatile(0x6000_0000 as *mut u32, b as u32);
        } else {
            while read_volatile(0x1000_0005 as *const u8) & 0x20 == 0 {}
            write_volatile(0x1000_0000 as *mut u8, b);
        }
    }
}

fn write(bytes: &[u8]) { for &b in bytes { uart(b); } }
fn hex(b: u8) {
    let digits = b"0123456789abcdef";
    uart(digits[(b >> 4) as usize]);
    uart(digits[(b & 15) as usize]);
}
fn word(x: usize) { for b in x.to_be_bytes() { hex(b); } }
fn finish() -> ! {
    write(b"END\n");
    loop { unsafe { asm!("wfi") } }
}

global_asm!(
    ".section .text.observers,\"ax\"",
    ".global mark_heads", "mark_heads:", "ret",
    ".global oom_wait", "oom_wait:", "wfi", "j oom_wait"
);
unsafe extern "C" {
    fn mark_heads(slots: usize, bytes: usize);
    fn oom_wait() -> !;
}

#[inline(never)]
#[unsafe(no_mangle)]
extern "C" fn allocation_exhausted(start: usize, amount: usize, cap: usize) -> ! {
    write(b"OOM ");
    word(start);
    uart(b' ');
    word(amount);
    uart(b' ');
    word(cap);
    write(b"\nEND\n");
    unsafe { oom_wait() }
}

#[panic_handler]
fn failed(_: &core::panic::PanicInfo) -> ! { write(b"PANIC\n"); finish() }

// Single hart. Interrupts remain disabled. No references to allocated data
// survive either call boundary at which the arena is reset.
struct Bump;
#[global_allocator]
static ALLOCATOR: Bump = Bump;
#[unsafe(link_section = ".arena")]
static mut MEMORY: [u8; CAP] = [0; CAP];
static mut USED: usize = 0;

unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe {
            let base = addr_of_mut!(MEMORY).cast::<u8>();
            let align = layout.align();
            let start = ((base.addr() + USED + align - 1) & !(align - 1)) - base.addr();
            if start > CAP || layout.size() > CAP - start {
                allocation_exhausted(start, layout.size(), CAP);
            }
            USED = start + layout.size();
            base.add(start)
        }
    }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}

#[inline(never)]
fn stream(data: &[u8], level: u8) {
    let mut buf = zero_bytes(zip::compress_bound(data.len()));
    let len = zip::compress(data, level, &mut buf);
    for &b in &buf[..len] { hex(b); }
}

#[unsafe(no_mangle)]
extern "C" fn firmware_main() -> ! {
    write(b"HEAP ");
    word(CAP);
    uart(b'\n');
    for level in 0..=10 {
        for (index, &data) in CASES.iter().enumerate() {
            write(b"CASE ");
            hex(level);
            uart(b' ');
            hex(index as u8);
            uart(b' ');
            unsafe { USED = 0; }
            if !app::comes_back(data, level) { write(b"MISMATCH\n"); finish(); }
            word(unsafe { USED });
            uart(b' ');
            unsafe { USED = 0; }
            stream(data, level);
            uart(b'\n');
        }
    }
    finish()
}
