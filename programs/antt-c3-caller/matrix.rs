// Mixed-radix index. Each UART record carries sixteen two-bit decisions.
// Values keep every source + key + mismatch adjustment in the i32 range.
const TOTAL: u32 = 4 * 4 * 3 * 3 * 64;

fn matrix_case(id: u32) -> (i32, i32, i32, Read, bool, bool, bool, bool, bool, bool) {
    assert!(id < TOTAL);
    let from = [i32::MIN + 16, 0, 32, i32::MAX - 32][(id % 4) as usize];
    let key = [-8, 0, 8, 16][((id / 4) % 4) as usize];
    let gap = [0, 8, 16][((id / 16) % 3) as usize];
    let read = [Read::Never, Read::Before, Read::After][((id / 48) % 3) as usize];
    let flags = id / 144;
    (from, key, gap, read, flags & 1 != 0, flags & 2 != 0, flags & 4 != 0,
     flags & 8 != 0, flags & 16 != 0, flags & 32 != 0)
}

pub fn report() {
    for start in (0..TOTAL).step_by(16) {
        let mut packed = 0;
        for i in 0..16 {
            let mask = case_dispatch(core::hint::black_box(start + i));
            assert!(mask < 4);
            packed |= mask << (2 * i);
        }
        for b in b"MATRIX " { ch(*b); }
        hex(start);
        ch(b' ');
        hex(packed);
        ch(b'\n');
    }
    for b in b"DONE\n" { ch(*b); }
}
