#![no_std]
#[no_mangle]
pub extern "C" fn greater(x:u32,y:u32)->u32{x.max(y)}
#[no_mangle]
pub extern "C" fn accumulate(x:u32,y:u32,z:u32)->u32{x.wrapping_mul(y).wrapping_add(z)}
#[no_mangle]
pub extern "C" fn increase(x:u32)->u32{x.wrapping_add(1)}
#[no_mangle]
pub extern "C" fn filter(a:u32,b:u32,c:u32)->u32{
    a.wrapping_mul(9).wrapping_add(b.wrapping_mul(3)).wrapping_add(c)
}
#[no_mangle]
pub extern "C" fn kind(h:u32)->u32{match (h>>8)&15 {1=>128,3=>256,_=>0}}
