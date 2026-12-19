#![no_std]
#![allow(dead_code,unused_variables,unused_imports,unused_mut,private_interfaces)]
macro_rules! entry {
 ($name:ident,$x:ident,$y:ident,$z:ident,$e:expr) => {
 #[no_mangle] pub extern "C" fn $name($x:u32,$y:u32,$z:u32)->u32 { ($e) as u32 }
 }
}
use core::{cmp,net::Ipv4Addr as Address};
trait Unicast {
 fn is_broadcast(&self)->bool;
 fn is_multicast(&self)->bool;
 fn is_unspecified(&self)->bool;
 @unicast@
}
impl Unicast for Address {
 fn is_broadcast(&self)->bool{Address::is_broadcast(self)}
 fn is_multicast(&self)->bool{Address::is_multicast(self)}
 fn is_unspecified(&self)->bool{Address::is_unspecified(self)}
}
struct Cidr {address:Address,prefix_len:u8}
impl Cidr {
 @netmask@
 @ip4:168@
 @broadcast@
 @contains@
}
fn cidr(x:u32,y:u32)->Cidr{Cidr{address:Address::from_bits(x),prefix_len:y.min(32) as u8}}
entry!(ref_unicast,x,y,z,Address::from_bits(x).x_is_unicast());
entry!(ref_netmask,x,y,z,cidr(0,x).netmask().to_bits());
entry!(ref_broadcast,x,y,z,cidr(x,y).broadcast().map_or(0,|a|a.to_bits()));
entry!(ref_contains,x,y,z,cidr(x,z).contains_addr(&Address::from_bits(y)));
struct Error;
type Result<T>=core::result::Result<T,Error>;
mod field {pub const DST_ADDR:core::ops::Range<usize>=16..20;pub const FLG_OFF:core::ops::Range<usize>=6..8;}
const HEADER_LEN:usize=8;
struct Buf(u32);
impl Buf{fn as_ref(&self)->&Self{self} fn len(&self)->usize{self.0 as usize}}
struct Ip {buffer:Buf,ihl:u8,total:u16}
impl Ip{
 fn header_len(&self)->u8{self.ihl*4}
 fn total_len(&self)->u16{self.total}
 @iplen@
 fn syn(&self)->bool{self.total&1!=0}
 fn fin(&self)->bool{self.total&2!=0}
 @segment@
}
struct Udp {buffer:Buf,n:u16}
impl Udp{fn len(&self)->u16{self.n} @udplen@}
struct NetworkEndian;
impl NetworkEndian{fn read_u16(d:&[u8])->u16{u16::from_be_bytes([d[0],d[1]])}}
struct Fragment<'a>{buffer:&'a [u8]}
impl Fragment<'_>{@fragment@}
fn packet(x:u32,y:u32,z:u32)->Ip{Ip{buffer:Buf(x),ihl:(y&15) as u8,total:z as u16}}
entry!(ref_iplen,x,y,z,packet(x,y,z).check_len().is_ok());
entry!(ref_udplen,x,y,z,Udp{buffer:Buf(x),n:y as u16}.check_len().is_ok());
entry!(ref_segment,x,y,z,packet(x&65535,y,z).segment_len());
entry!(ref_fragment,x,y,z,Fragment{buffer:&[0,0,0,0,0,0,(x>>8)as u8,x as u8]}.frag_offset());
struct SeqNumber(i32);
impl SeqNumber{@seq@}
entry!(ref_seq,x,y,z,SeqNumber(x as i32).partial_cmp(&SeqNumber(y as i32)).unwrap() as i32+1);
@checksum@
@combine@
entry!(ref_checksum,x,y,z,propagate_carries(x));
entry!(ref_combine,x,y,z,combine(&[x as u16,y as u16,z as u16]));
struct Mac([u8;6]);
impl Mac{
 fn is_broadcast(&self)->bool{self.0==[255;6]}
 fn is_multicast(&self)->bool{self.0[0]&1==1}
 @mac@
}
entry!(ref_mac,x,y,z,Mac([x as u8;6]).is_unicast());
struct Frame(u32,u32);
impl Frame{
 fn key_identifier_mode(&self)->u8{(self.0&3) as u8}
 fn frame_counter_suppressed(&self)->bool{self.1&1!=0}
 @key@
 @security@
}
entry!(ref_key,x,y,z,Frame(x,0).key_identifier_length().unwrap());
entry!(ref_security,x,y,z,Frame(x,y).security_header_len());
const RTTE_MIN_MARGIN:u32=5;
const RTTE_MIN_RTO:u32=10;
const RTTE_MAX_RTO:u32=10000;
struct Duration(u64);
impl Duration {fn from_millis(x:u64)->Self{Self(x)} fn total_millis(self)->u64{self.0}}
macro_rules! tcp_trace {($($t:tt)*)=>{}}
struct Estimator {rtt:u32,deviation:u32,rto_count:u32}
impl Estimator {
 @rto@
 @sample@
}
fn est(x:u32,y:u32)->Estimator{Estimator{rtt:x&65535,deviation:y&65535,rto_count:0}}
entry!(ref_rto,x,y,z,est(x,y).retransmission_timeout().0);
entry!(ref_sample,x,y,z,{let mut s=est(x,y);s.sample(z&65535);s.rtt|(s.deviation<<16)});
struct Socket{rx_buffer:Buf,remote_win_shift:u8}
impl Buf{fn window(&self)->usize{self.len()}}
impl Socket{@window@}
entry!(ref_window,x,y,z,Socket{rx_buffer:Buf(x),remote_win_shift:y.min(14) as u8}.scaled_window());
