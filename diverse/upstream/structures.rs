#![no_std]
#![allow(dead_code,unused_variables,unused_imports,unused_mut,private_interfaces)]
macro_rules! entry {
 ($name:ident,$x:ident,$y:ident,$z:ident,$e:expr) => {
 #[no_mangle] pub extern "C" fn $name($x:u32,$y:u32,$z:u32)->u32 { ($e) as u32 }
 }
}
use core::{ptr,mem::{self,ManuallyDrop},borrow::Borrow,num::NonZeroU32};
struct HashValue(u16);
impl HashValue{
 @map:62@
 @probe@
}
struct Pos{nz:NonZeroU32}
impl Pos{@position@}
entry!(ref_probe,x,y,z,HashValue(x as u16).probe_distance(255,y as usize));
entry!(ref_position,x,y,z,Pos::new((x&65535)as usize,HashValue(y as u16)).nz.get());
struct Map<K,V>([(K,V);2]);
impl<K,V> Map<K,V>{
 fn iter(&self)->impl Iterator<Item=(&K,&V)>{self.0.iter().map(|(k,v)|(k,v))}
 @lookup@
}
entry!(ref_lookup,x,y,z,{let [a,b,c,d]=x.to_le_bytes(); Map([(a,b),(c,d)]).get(&(y as u8)).map_or(u32::MAX,|v|*v as u32)});
struct Vec<T>{buf:[T;4],len:usize}
impl<T:Copy> Vec<T>{
 fn as_ptr(&self)->*const T{self.buf.as_ptr()}
 fn as_mut_ptr(&mut self)->*mut T{self.buf.as_mut_ptr()}
 fn as_mut_slice(&mut self)->&mut [T]{&mut self.buf[..self.len]}
 fn len(&self)->usize{self.len}
 fn capacity(&self)->usize{4}
 unsafe fn pop_unchecked(&mut self)->T{self.len-=1;self.buf[self.len]}
 unsafe fn push_unchecked(&mut self,v:T){self.buf[self.len]=v;self.len+=1}
 @vec:430@
 @vec:508@
 @vec:496@
 @swap@
 @erase@
 @insert@
}
struct Hole<'a,T>{data:&'a mut [T],elt:ManuallyDrop<T>,pos:usize}
impl<'a,T> Hole<'a,T>{
 @heap:398@
 @heap:409@
 @heap:415@
 @heap:423@
 @heap:433@
}
impl<T> Drop for Hole<'_,T>{@heap:510@}
struct K;
impl K{fn ordering()->core::cmp::Ordering{core::cmp::Ordering::Greater}}
struct Heap<T>{data:Vec<T>}
impl<T:Ord+Copy> Heap<T>{
 fn len(&self)->usize{self.data.len}
 fn is_empty(&self)->bool{self.len()==0}
 @pop@
 @push@
 @heap:300@
 @heap:333@
 @heap:345@
 @heap:365@
}
fn v(x:u32,len:usize)->Vec<u8>{Vec{buf:x.to_le_bytes(),len}}
entry!(ref_push,x,y,z,{let mut h=Heap{data:v(x,2)};h.push(y as u8).unwrap();u32::from_le_bytes(h.data.buf)&0xffffff});
entry!(ref_pop,x,y,z,{let mut h=Heap{data:v(x,3)};h.pop();u32::from_le_bytes(h.data.buf)&65535});
macro_rules! by_index{($v:ident,$op:ident,$i:expr $(,$a:expr)*)=>{{
 let f=|mut b:Vec<u8>,i:usize|{let _=b.$op(i $(,$a)*);u32::from_le_bytes(b.buf)};
 match $i&3{0=>f($v,0),1=>f($v,1),2=>f($v,2),_=>f($v,3)}
}}}
entry!(ref_swap,x,y,z,{let a=v(x,4);by_index!(a,swap_remove,y)&0xffffff});
entry!(ref_insert,x,y,z,{let a=v(x,3);by_index!(a,insert,y,z as u8)});
entry!(ref_erase,x,y,z,{let a=v(x,4);by_index!(a,remove,y)&0xffffff});

mod bits{
 use core::cmp::Ordering;
 type Block=usize;
 const BITS:usize=32;
 @bits:50@
 trait IndexRange {fn start(&self)->Option<usize>;fn end(&self)->Option<usize>;}
 impl IndexRange for core::ops::Range<usize>{fn start(&self)->Option<usize>{Some(self.start)}fn end(&self)->Option<usize>{Some(self.end)}}
 @bits:1213@
 impl Masks{@bits:1222@}
 impl Iterator for Masks{type Item=(usize,usize);@bits:1250@}
 trait Lane{fn andnot(self,b:Self)->Self;fn is_empty(self)->bool;}
 impl Lane for usize{fn andnot(self,b:Self)->Self{self&!b}fn is_empty(self)->bool{self==0}}
 struct FixedBitSet{length:usize,data:[usize;1]}
 impl FixedBitSet{
 fn len(&self)->usize{self.length}
 fn as_simd_slice(&self)->&[usize]{&self.data}
 fn as_mut_simd_slice(&mut self)->&mut [usize]{&mut self.data}
 unsafe fn get_unchecked(&self,i:usize)->&usize{self.data.get_unchecked(i)}
 unsafe fn get_unchecked_mut(&mut self,i:usize)->&mut usize{self.data.get_unchecked_mut(i)}
 @bits:392@
 @bits:408@
 @bits:564@
 @bits:195@
 @copy@
 @toggle@
 @subset@
 @difference@
 @ones@
 }
 fn b(x:u32)->FixedBitSet{FixedBitSet{length:32,data:[x as usize]}}
 entry!(ref_copy,x,y,z,{let mut s=b(x);s.copy_bit((y&31)as usize,(z&31)as usize);s.data[0]});
 entry!(ref_toggle,x,y,z,{let mut s=b(x);if y==32{s.toggle_range(32..32)}else if z==32{s.toggle_range((y&31)as usize..32)}else{let a=(y&31)as usize;let b=(z&31)as usize;s.toggle_range(a.min(b)..b)};s.data[0]});
 entry!(ref_difference,x,y,z,{let mut s=b(x);s.difference_with(&b(y));s.data[0]});
 entry!(ref_subset,x,y,z,b(x).is_subset(&b(y)));
 entry!(ref_ones,x,y,z,b(x).count_ones(0..8));
}
mod rect{
 use core::{cmp::min,ops::{RangeInclusive,Add,Sub}};
 #[derive(Copy,Clone)]struct Point{x:i32,y:i32}
 #[derive(Copy,Clone)]struct Size{width:u32,height:u32}
 #[derive(Copy,Clone)]struct Rectangle{top_left:Point,size:Size}
 impl Point{
 const fn new(x:i32,y:i32)->Self{Self{x,y}}
 const fn zero()->Self{Self::new(0,0)}
 fn component_max(self,b:Self)->Self{Self::new(self.x.max(b.x),self.y.max(b.y))}
 fn component_min(self,b:Self)->Self{Self::new(self.x.min(b.x),self.y.min(b.y))}
 }
 impl Size{
 const fn new_equal(n:u32)->Self{Self{width:n,height:n}}
 const fn zero()->Self{Self::new_equal(0)}
 const fn saturating_sub(self,b:Self)->Self{Self{width:self.width.saturating_sub(b.width),height:self.height.saturating_sub(b.height)}}
 const fn div_u32(self,n:u32)->Self{Self{width:self.width/n,height:self.height/n}}
 fn from_bounding_box(a:Point,b:Point)->Self{Self{width:a.x.abs_diff(b.x)+1,height:a.y.abs_diff(b.y)+1}}
 }
 impl Add<Size> for Point{type Output=Point;fn add(self,b:Size)->Point{Point::new(self.x+b.width as i32,self.y+b.height as i32)}}
 impl Sub for Point{type Output=Point;fn sub(self,b:Point)->Point{Point::new(self.x-b.x,self.y-b.y)}}
 @rect:76@
 @rect:548@
 impl Rectangle{
 @rect:82@
 @rect:87@
 @rect:110@
 @rect:127@
 @inside@
 @intersection@
 @center@
 }
 fn point(x:u32)->Point{Point::new((x&255)as i32,((x>>8)&255)as i32)}
 fn rect(x:u32,y:u32)->Rectangle{Rectangle::new(point(x),Size{width:y&255,height:(y>>8)&255})}
 fn line(x:u32)->Rectangle{rect(x&255,256|((x>>8)&255))}
 entry!(ref_inside,x,y,z,rect(x,y).contains(point(z)));
 entry!(ref_intersection,x,y,z,line(x).intersection(&line(y)).size.width);
 entry!(ref_center,x,y,z,{let c=rect(x,y).center();c.x as u32|((c.y as u32)<<16)});
}
