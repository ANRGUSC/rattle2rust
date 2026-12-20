#![no_std]
extern crate program;
extern "C" {
    fn operation(code: u32, x: u32, y: u32) -> u32;
}
fn host(code: u32, x: u32, y: u32) -> u32 {
    unsafe { operation(code, x, y) }
}
#[no_mangle]
pub extern "C" fn translated(state: &mut [u32; 128], event: u32, arg: u32) {
    program::program(state, event, arg, host);
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop { core::hint::spin_loop(); } }
