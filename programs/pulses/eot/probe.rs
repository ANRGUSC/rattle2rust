#![allow(unused_variables)]
include!("program.rt");

use std::cell::Cell;
use std::io::{self, BufRead};

thread_local! {
    static POLICY: Cell<([u32;3], usize, u32)> = const { Cell::new(([0;3], 0, 0)) };
}

fn operation(code: u32, x: u32, y: u32) -> u32 {
    let (replies, mut pos, calls) = POLICY.get();
    let result = if code == 970 || code == 974 {
        pos += 1;
        replies[pos-1]
    } else {
        0xdead0000 ^ calls.wrapping_mul(0x9e3779b9)
    };
    POLICY.set((replies, pos, calls+1));
    println!("{code} {x} {y} {result}");
    result
}

fn main() {
    for line in io::stdin().lock().lines() {
        let values: Vec<u32> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        POLICY.set((values.try_into().unwrap(), 0, 0));
        let mut memory: [u32;128] = std::array::from_fn(|i| 0x80000000 + i as u32);
        let before = memory;
        program(&mut memory, 0, 0, operation);
        assert_eq!(memory, before);
        let (_, pos, n) = POLICY.get();
        assert_eq!(pos, 3);
        for i in 0..4 {
            program(&mut memory, 1, i, operation);
            assert_eq!(memory, before);
        }
        assert_eq!(n, POLICY.get().2);
        println!("RETURN");
    }
}
