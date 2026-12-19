#![no_std]
#![allow(dead_code,unused_variables,unused_imports,unused_mut,private_interfaces)]
macro_rules! entry {
 ($name:ident,$x:ident,$y:ident,$z:ident,$e:expr) => {
 #[no_mangle] pub extern "C" fn $name($x:u32,$y:u32,$z:u32)->u32 { ($e) as u32 }
 }
}
mod fug {
 use core::cmp::Ordering;
 #[derive(Copy,Clone)] pub struct Instant<T,const NOM:u32,const DENOM:u32>{pub ticks:T}
 pub struct Duration<T,const NOM:u32,const DENOM:u32>{pub ticks:T}
 macro_rules! impl_int {($i:ty)=>{
 impl<const NOM:u32,const DENOM:u32> Duration<$i,NOM,DENOM>{const fn from_ticks(ticks:$i)->Self{Self{ticks}}}
 impl<const NOM:u32,const DENOM:u32> Instant<$i,NOM,DENOM>{
 @order@
 @elapsed@
 }
 }}
 impl_int!(u32);
}
fn instant(ticks:u32)->fug::Instant<u32,1,1000>{fug::Instant{ticks}}
entry!(ref_order,x,y,z,instant(x).const_cmp(instant(y)) as i32+1);
entry!(ref_elapsed,x,y,z,instant(x).checked_duration_since(instant(y)).map_or(u32::MAX,|v|v.ticks));
#[derive(Clone,Copy,PartialEq,PartialOrd)]struct Instant{ticks:u64}
#[derive(Clone,Copy)]struct Duration{ticks:u64}
const TICK_HZ:u64=32768;
const GCD_1K:u64=8;
@duration:201@
impl Instant{@since@}
impl Duration{@period@ @ticks@}
entry!(ref_since,x,y,z,Instant{ticks:x.into()}.saturating_duration_since(Instant{ticks:y.into()}).ticks);
entry!(ref_period,x,y,z,Duration::from_hz(x.into()).ticks);
entry!(ref_ticks,x,y,z,Duration::from_millis((x&65535).into()).ticks);
mod timer{
 use core::sync::atomic::{compiler_fence,Ordering};
 mod critical_section{pub fn with<R>(f:impl FnOnce(())->R)->R{f(())}}
 pub trait TimerValue{const BITS:u32;}
 impl TimerValue for u16{const BITS:u32=16;}
 pub trait TimerOps:Sized+Copy{const ONE:Self;const MAX:Self;fn xor(self,b:Self)->Self;fn and(self,b:Self)->Self;fn add(self,b:Self)->Self;fn left_shift(self,b:u32)->Self;}
 @half:156@
 impl_timer_ops!(u32);
 @extend@
}
entry!(ref_extend,x,y,z,timer::calculate_now::<_,_,_,_,u32>(||x as u16,||y as u16));
mod tcp {
 type Instant=u64;
 #[derive(Clone,Copy)]struct Duration(u64);
 impl Duration{fn from_millis(x:u64)->Self{Self(x)}}
 impl core::ops::Add<Duration> for u64{type Output=Duration;fn add(self,d:Duration)->Duration{Duration(self+d.0)}}
 enum Timer{FastRetransmit,Retransmit{expires_at:Instant,delay:Duration}}
 impl Timer{@retry@}
 entry!(ref_retry,x,y,z,{let t=if z!=0{Timer::FastRetransmit}else{Timer::Retransmit{expires_at:y.into(),delay:Duration(10)}};t.should_retransmit(x.into()).map_or(u32::MAX,|d|d.0 as u32)});
}
