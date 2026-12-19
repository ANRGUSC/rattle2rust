#![no_std]
#![allow(dead_code,unused_variables,unused_imports,unused_mut,private_interfaces)]
macro_rules! entry {
 ($name:ident,$x:ident,$y:ident,$z:ident,$e:expr) => {
 #[no_mangle] pub extern "C" fn $name($x:u32,$y:u32,$z:u32)->u32 { ($e) as u32 }
 }
}
use core::{cmp,slice,cell::{Cell,UnsafeCell},num::NonZeroUsize,sync::atomic::Ordering::{self,*}};
struct Deque<T,const N:usize>{front:usize,back:usize,full:bool,buffer:[T;N]}
impl<T,const N:usize> Deque<T,N>{
 @next@
 @prev@
 @depth@
 @deque:134@
 @slice@
}
fn deque(x:u32,y:u32,z:u32)->Deque<u8,17>{Deque{front:x as usize,back:y as usize,full:z!=0,buffer:[0;17]}}
entry!(ref_next,x,y,z,Deque::<u8,17>::increment(x as usize));
entry!(ref_prev,x,y,z,Deque::<u8,17>::decrement(x as usize));
entry!(ref_depth,x,y,z,deque(x,y,z).len());
entry!(ref_slice,x,y,z,deque(x,y,z).as_slices().0.len());
struct Observer(usize,usize);
fn modulus(_: &Observer)->NonZeroUsize{NonZeroUsize::new(64).unwrap()}
impl Observer{
 fn capacity(&self)->NonZeroUsize{NonZeroUsize::new(32).unwrap()}
 fn read_index(&self)->usize{self.0}
 fn write_index(&self)->usize{self.1}
 @occupied@
 @free@
}
entry!(ref_occupied,x,y,z,Observer(x as usize,y as usize).occupied_len());
entry!(ref_free,x,y,z,Observer(x as usize,y as usize).vacant_len());
struct Snapshot(Cell<usize>);
impl Snapshot{
 fn load(&self,_:Ordering)->usize{self.0.get()}
 fn store(&self,x:usize,_:Ordering){self.0.set(x)}
}
fn snap(x:u32)->Snapshot{Snapshot(Cell::new(x as usize))}
struct Queue<const N:usize>{head:Snapshot,tail:Snapshot}
impl<const N:usize> Queue<N>{
 @spsc:124@
 @full@
}
entry!(ref_full,x,y,z,Queue::<16>{head:snap(x&15),tail:snap(y&15)}.is_full());
mod grant {
 use super::*;
 use core::{slice::from_raw_parts_mut,cmp::min,ptr::NonNull,marker::PhantomData};
 enum Error{GrantInProgress,InsufficientSize}
 type Result<T>=core::result::Result<T,Error>;
 struct Busy;
 impl Busy{fn store(&self,_:bool,_:Ordering){}}
 mod atomic{pub fn swap(_:&super::Busy,_:bool,_:super::Ordering)->bool{false}}
 struct Inner<const N:usize>{read:Snapshot,write:Snapshot,reserve:Snapshot,write_in_progress:Busy,buf:UnsafeCell<[u8;N]>}
 struct GrantW<'a,const N:usize>{buf:&'a mut [u8],bbq:NonNull<Inner<N>>,to_commit:usize}
 struct Producer<'a,const N:usize>{bbq:NonNull<Inner<N>>,marker:PhantomData<&'a mut Inner<N>>}
 impl<'a,const N:usize> Producer<'a,N>{
 @grant@
 @remaining@
 }
 fn query(x:u32,y:u32,z:u32,exact:bool)->usize{
 let inner=Inner{read:snap(x),write:snap(y),reserve:snap(0),write_in_progress:Busy,buf:UnsafeCell::new([0;64])};
 let mut p=Producer{bbq:NonNull::from(&inner),marker:PhantomData};
 if exact {let n=(z&255)as usize;if p.grant_exact(n).is_ok(){inner.reserve.0.get()-n}else{usize::MAX}}
 else{p.grant_max_remaining(z as usize).map_or(0,|g|g.buf.len())}
 }
 entry!(ref_grant,x,y,z,query(x,y,z,true));
 entry!(ref_remaining,x,y,z,query(x,y,z,false));
}
struct Ring<T>{storage:[T;64],read_at:usize,length:usize}
impl<T> Ring<T>{
 @ring:49@
 @ring:55@
 @ring:71@
 @ring:76@
 @contig@
 @ring:87@
 @ring:98@
 @ring:181@
 @ring:205@
 @enqueue@
 @ring:239@
 @dequeue@
 @allocated@
}
fn ring(x:u32,y:u32)->Ring<()> {Ring{storage:[();64],read_at:(x&63)as usize,length:y as usize}}
entry!(ref_contig,x,y,z,ring(x,y).contiguous_window());
entry!(ref_enqueue,x,y,z,ring(0,x).enqueue_slice(&[();64][..y as usize]));
entry!(ref_dequeue,x,y,z,ring(x,y).dequeue_many(z as usize).len());
entry!(ref_allocated,x,y,z,ring(0,x).get_allocated(y as usize,z as usize).len());
struct Full;
struct PacketMetadata;
impl PacketMetadata{fn padding(_:usize)->Self{Self} fn packet<T>(_:usize,_:T)->Self{Self}}
struct Metadata(PacketMetadata);
impl Metadata{fn is_full(&self)->bool{false} fn enqueue_one(&mut self)->Result<&mut PacketMetadata,Full>{Ok(&mut self.0)}}
struct Packet<H>{metadata_ring:Metadata,payload_ring:Ring<u8>,marker:core::marker::PhantomData<H>}
impl<H> Packet<H>{@packet@}
entry!(ref_packet,x,y,z,{
 let mut q=Packet{metadata_ring:Metadata(PacketMetadata),payload_ring:Ring{storage:[0;64],read_at:(x-y)as usize,length:(64-x)as usize},marker:core::marker::PhantomData};
 q.enqueue(z as usize,()).is_ok()
});
#[derive(Clone,Copy)]struct Contig{hole_size:usize,data_size:usize}
impl Contig{
 @assembler:69@
 @assembler:77@
 @trim@
}
struct Assembler{contigs:[Contig;1]}
impl Assembler{
 @assembler:147@
 @front@
}
entry!(ref_front,x,y,z,Assembler{contigs:[Contig{hole_size:x as usize,data_size:y as usize}]}.peek_front());
entry!(ref_trim,x,y,z,{let mut c=Contig{hole_size:(x&65535)as usize,data_size:(y&65535)as usize};c.shrink_hole_to(z as usize);c.data_size});
