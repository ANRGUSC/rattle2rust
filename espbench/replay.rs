#![no_std]
#![no_main]
extern crate program;
use core::arch::{asm,global_asm};
// The runner is separate from the no_std device library.
global_asm!(".globl _start","_start:","call run");
fn exit(code: u32)->! {unsafe {asm!("ecall",in("a0") code,in("a7") 93u32,options(noreturn))}}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo)->! {exit(11)}
static DATA:&[u8]=include_bytes!("events.bin");
static mut CUR:usize=0;
fn word()->u32 {
    let i=unsafe{let i=CUR;CUR+=4;i};
    u32::from_le_bytes(DATA[i..i+4].try_into().unwrap())
}
fn device(op:u32,a:u32,b:u32)->u32 {
    if op==0 || op!=word() || a!=word() || b!=word() {exit(12)}
    word()
}
#[no_mangle]
pub extern "C" fn run()->! {
    let mut s=[0u32;128];
    while unsafe{CUR}<DATA.len(){
        if word()!=0 {exit(13)}
        let event=word();let arg=word();let _=word();
        if event==0 {s.fill(0);}
        program::program(&mut s,event,arg,device);
    }
    exit(0)
}
