// Linked to the same sparse arena and Step.rt as the banked self-tests.
// Input contains the translated program, import PCs and initial memory only.
extern "C" {
    fn record_call(pc: u32, args: *const u32);
    fn record_word(j: u32, v: u32);
}

#[no_mangle]
pub extern "C" fn run_live(s: &mut Memory) -> u32 {
    s.0.fill(0);
    s.0[513] = 514;
    let words = read(0) as usize;
    let imports = read(1) as usize;
    let code = 2 + imports;
    let mut cursor = code + 2 * words;
    for _ in 0..read(cursor) {
        cursor += 2;
        s[33 + read(cursor - 1) as usize] = read(cursor);
    }
    s[32] = 65536;
    let mut steps = 0;
    while s[32] as usize != 65536 + 4 * words {
        let pc = s[32] as usize;
        if pc < 65536 || pc >= 65536 + 4 * words || pc % 4 != 0 || steps >= 100000 {
            return 0;
        }
        if (2..code).any(|j| read(j) as usize == pc) {
            let args: [u32; 8] = core::array::from_fn(|i| s[10 + i]);
            unsafe { record_call(pc as u32, args.as_ptr()); }
        }
        let j = code + (pc - 65536) / 2;
        program(s, read(j), read(j + 1), reject);
        steps += 1;
    }
    for j in 0..33 {
        unsafe { record_word(j as u32, s[j]); }
    }
    for i in 0..98304 {
        let v = s[32801 + i];
        if v != 0 {
            unsafe { record_word(33 + i as u32, v); }
        }
    }
    steps
}
