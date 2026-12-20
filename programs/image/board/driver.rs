#![no_std]
use core::ops::{Index, IndexMut};
static DATA: &[u8] = include_bytes!("bank.bin");
static ZERO: u32 = 0;
fn read(i: usize) -> u32 {
    let j = i * 4;
    u32::from_le_bytes(DATA[j..j + 4].try_into().unwrap())
}
extern "C" {
    fn abort() -> !;
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { abort() }
}
fn reject(_: u32, _: u32, _: u32) -> u32 {
    panic!()
}

// 513 virtual pages. Page zero in the directory means unallocated.
// Word 513 holds the next free frame.
#[repr(C)]
pub struct Memory([u32; 32768]);
impl Index<usize> for Memory {
    type Output = u32;
    fn index(&self, i: usize) -> &u32 {
        assert!(i < 131105);
        let base = self.0[i >> 8] as usize;
        if base == 0 {
            &ZERO
        } else {
            &self.0[base + (i & 255)]
        }
    }
}
impl IndexMut<usize> for Memory {
    fn index_mut(&mut self, i: usize) -> &mut u32 {
        assert!(i < 131105);
        let p = i >> 8;
        if self.0[p] == 0 {
            let next = self.0[513];
            assert!(next + 256 <= 32768);
            self.0[p] = next;
            self.0[513] = next + 256;
        }
        &mut self.0[self.0[p] as usize + (i & 255)]
    }
}

#[no_mangle]
pub extern "C" fn cases() -> u32 {
    read(0)
}
#[no_mangle]
pub extern "C" fn evaluate(id: u32, s: &mut Memory) -> u32 {
    if id >= cases() {
        return 1;
    }
    let offset = read(1 + id as usize) as usize;
    let n = read(offset) as usize;
    let steps = read(offset + 1);
    let code = offset + 2;
    let mut src = code + 2 * n;
    s.0.fill(0);
    s.0[513] = 514;
    for _ in 0..2 {
        let base = read(src) as usize;
        let size = read(src + 1) as usize;
        src += 2;
        for i in 0..size {
            let v = read(src + i);
            if v != 0 {
                s[base + i] = v;
            }
        }
        src += size;
    }
    s[32] = 65536;
    let mut expected = [0u32; 33];
    expected[32] = 65536;
    for _ in 0..steps {
        let pc = s[32] as usize;
        if pc < 65536 || pc >= 65536 + 4 * n || pc % 4 != 0 {
            return 2;
        }
        let at = code + (pc - 65536) / 2;
        program(s, read(at), read(at + 1), reject);
        expected[32] = expected[32].wrapping_add(4);
        while read(src) != 33 {
            expected[read(src) as usize] = read(src + 1);
            src += 2;
        }
        src += 1;
        for i in 0..33 {
            if expected[i] != s[i] {
                return 3;
            }
        }
    }
    for i in 0..98304 {
        let value = if read(src) == i {
            src += 2;
            read(src - 1)
        } else {
            0
        };
        if value != s[33 + 32768 + i as usize] {
            return 4;
        }
    }
    if read(src) != 98304 {
        return 5;
    }
    0
}
