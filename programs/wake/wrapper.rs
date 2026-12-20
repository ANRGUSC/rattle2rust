#![no_std]
extern crate program;
extern "C" {
    fn operation(code: u32, x: u32, y: u32) -> u32;
}
fn host(code: u32, x: u32, y: u32) -> u32 {
    unsafe { operation(code, x, y) }
}
#[no_mangle]
pub extern "C" fn translated(n: u32) -> u32 {
    let mut state = [0; 128];
    program::program(&mut state, 0, n, host);
    state[0]
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop { core::hint::spin_loop(); }
}
