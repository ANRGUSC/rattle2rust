#![no_std]
#![no_main]
#![allow(dead_code, private_interfaces)]
use core::arch::{asm, global_asm};
use core::panic::PanicInfo;

global_asm!(".section .text.entry,\"ax\"; .global _start; _start: li sp, 0x3fcc0000; call shape_main; 1: wfi; j 1b");

mod port {
use super::{ch, hex};
include!("generated.rs");

const INSTS: usize = INSTRUCTIONS;
const REGS: usize = REGISTERS;

const P: Reg = Reg{id:0};
const Q: Reg = Reg{id:1};
const V: Reg = Reg{id:2};
const CAP: usize = 16;

extern "C" fn lower_row(row:u32, high:bool)->u32 {
    unsafe extern "C" { #[link_name="lower_row"] fn linked_lower_row(row:u32, high:bool)->u32; }
    unsafe { linked_lower_row(row, high) }
}

#[derive(Clone, Copy)]
pub struct Func {
    insts: [Inst; CAP],
    ninsts: usize,
    nregs: usize,
    last: Operand,
}
impl Func {
    fn empty() -> Self { Self{insts:[Inst::Nop;CAP],ninsts:0,nregs:0,last:Operand::Imm{bits:0}} }
}
mod build {
    use super::*;
    pub fn push(f: &mut Func, i: Inst) { f.insts[f.ninsts]=i; f.ninsts+=1; }
}
fn open(f: &mut Func, params: usize) -> Label {
    *f=Func::empty();
    f.nregs=params;
    Label{id:0}
}
fn local(f:&mut Func)->Reg { let r=Reg{id:f.nregs as u32}; f.nregs+=1; r }
fn give(f:&mut Func, _entry:Label, result:Operand){ f.last=result; }

#[derive(Clone, Copy)]
enum Link { End, Row { row:u32 } }
struct Values { writer:[Link;CAP] }
struct Places { loads:[Option<u32>;CAP] }
struct Dom { first:[u32;2], size:[u32;2] }
struct Analyses { dom: Dom }
struct Version { nth:u64 }
#[derive(Clone, Copy)]
enum Key { Empty, Load {w:Width, addr:Addr, class:Class, version:u64} }
impl Key {
    fn hash(&self)->u64 {
        // Exact upstream load arm; Empty is only unused slot initialization.
        match *self {
            Key::Load{addr,version,..}=>mix_addr(1,addr)^version,
            Key::Empty=>panic!(),
        }
    }
    fn same_key(&self,b:&Key)->bool {
        // Exact upstream load/load branch, all other reachable cases false.
        match *self {
            Key::Load {w,addr,class,version} => {
                if let Key::Load {w:x,addr:at,class:c,version:v} = *b {
                    return w == x && same_addr(addr, at) && class == c && version == v;
                }
            }
            Key::Empty=>{}
        }
        false
    }
}
#[derive(Clone,Copy)]
struct Entry { block:Label, next:u32, key:Key, value:Operand }
struct Table {
    buckets:[u32;64], nbuckets:usize, entries:[Entry;CAP], nentries:usize,
    newest:u64, oldest:usize,
}
impl Table {
    fn empty()->Self {
        let entry=Entry{block:Label{id:0},next:0,key:Key::Empty,value:Operand::Imm{bits:0}};
        Self {buckets:[0;64], nbuckets:0,entries:[entry;CAP],nentries:0,newest:0,oldest:0}
    }
}
struct Tables {
    values:Values, places:Places, lanes: LaneSet, table:Table
}
pub struct Walk<'a> {
    f:&'a Func, out:&'a Func, t:&'a Tables, analyses:&'a Analyses, block:Label,version:Version,
}

#[inline(never)]
fn prior_load(input:&Func, dst:Reg)->(u32,Addr) {
    for (i,inst) in input.insts[..input.ninsts].iter().enumerate() {
        if let Inst::Load{dst:r,addr,..}=*inst {
            if r.id==dst.id { return (i as u32,addr); }
        }
    }
    panic!()
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn case_dispatch(id:u32)->u32 {
    // Original simplify shape suite's parameters, plus isolated lookup controls.
    #[cfg(not(matrix))]
    let (from, key, gap, read, lanes): (i32,i32,i32,Read,bool) = match id {
        0=>(32,0,8,Read::Never,false),
        1=>(32,0,8,Read::Never,true),
        2=>(32,8,8,Read::Never,true),
        3=>(32,0,16,Read::Never,true),
        4=>(32,0,8,Read::Before,true),
        5=>(32,0,8,Read::After,true),
        6=>(0,0,8,Read::Never,true),
        7..=10=>(32,0,8,Read::Never,true),
        _=>return 0xffffffff,
    };
    #[cfg(not(matrix))]
    let (missing, stale, foreign, mismatch) = (id==7, id==8, id==9, id==10);
    #[cfg(matrix)]
    let (from, key, gap, read, lanes, missing, stale, foreign, mismatch, collision) = matrix_case(id);
    let mut f=Func::empty();
    copy_after_key(&mut f,from,key,gap,read);
    // Registers 3,4,5 are the actual fixture's seen, low and high definitions.
    let seen=Reg{id:3}; let low=Reg{id:4}; let high=Reg{id:5};
    let (seen_row, mut seen_at)=prior_load(&f,seen);
    let (_, low_at)=prior_load(&f,low); let (_,high_at)=prior_load(&f,high);
    let analyses=Analyses{dom:Dom{first:[0,1],size:[1,1]}};
    let block=Label{id:0};
    let mut table=Table::empty();
    table.clear(2*f.ninsts);
    let k=key_of(if stale {2}else{1},Class::Int,Width::W64,seen_at);
    table.add_by(&analyses.dom,k,k.hash(),reg(seen),Label{id:if foreign{1}else{0}});
    #[cfg(matrix)]
    if collision {
        // Width participates in key equality but not the hash. A successful
        // lookup must skip this newest entry and follow the prior link.
        let other = key_of(if stale {2} else {1}, Class::Int, Width::W32, seen_at);
        assert!(other.hash() == k.hash());
        table.add_by(&analyses.dom, other, other.hash(), reg(V), block);
    }
    let mut writer=[Link::End;CAP];
    if !missing {writer[seen.id as usize]=Link::Row{row:seen_row};}
    let mut loads=[None;CAP];
    for (i,x) in f.insts[..f.ninsts].iter().enumerate() {
        if let Inst::Load{dst,..}=*x {loads[dst.id as usize]=Some(i as u32);}
    }
    let t=Tables{table, values:Values{writer}, places:Places{loads},
                 lanes:LaneSet{widths:[if lanes{u64::MAX}else{0};8]}};
    // Explicit prefix projection from the pinned input Mid, not a capture of all
    // prior optimization choices. The recorded table load precedes both candidates.
    let mut out=f;
    out.ninsts=usize::try_from(loads[high.id as usize].unwrap()).unwrap();
    if mismatch {
        seen_at.disp+=8;
        out.insts[seen_row as usize]=Inst::Load{w:Width::W64,dst:seen,addr:seen_at};
    }
    let w=Walk{f:&f,out:&out,t:&t,analyses:&analyses,block,version:Version{nth:1}};
    (is_parted(&w,low,Width::W64,low_at) as u32)
      | ((is_parted(&w,high,Width::W64,high_at) as u32)<<1)
}
#[cfg(matrix)]
include!("matrix.rs");

#[cfg(not(matrix))]
pub fn report() {
    for id in 0..=10 {
        for b in b"RSHAPE " { ch(*b); }
        hex(id);
        ch(b' ');
        hex(case_dispatch(core::hint::black_box(id)));
        ch(b'\r'); ch(b'\n');
    }
}
}

fn ch(byte:u8) {unsafe {core::ptr::write_volatile(0x6000_0000usize as *mut u32, byte as u32)}}
fn hex(n:u32) {
    for i in (0..8).rev() {
        let d=(n>>(i*4)) as u8 & 15;
        ch(if d<10 {b'0'+d}else{b'a'+d-10});
    }
}
#[unsafe(no_mangle)]
extern "C" fn shape_main()->! { port::report(); stop() }
fn stop()->! { loop {unsafe{asm!("wfi")}} }
#[panic_handler]
fn panic(_: &PanicInfo)->! { for b in b"PANIC\r\n" {ch(*b);} stop() }

#[unsafe(no_mangle)]
unsafe extern "C" fn memset(dst:*mut u8, value:i32, n:usize)->*mut u8 {
    for i in 0..n { unsafe { dst.add(i).write_volatile(value as u8); } }
    dst
}
#[unsafe(no_mangle)]
unsafe extern "C" fn memcpy(dst:*mut u8, src:*const u8, n:usize)->*mut u8 {
    for i in 0..n { unsafe { dst.add(i).write_volatile(src.add(i).read_volatile()); } }
    dst
}
