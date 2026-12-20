// Freestanding RV32 test device. No OS access other than writing records and exit.
typedef unsigned u;
typedef unsigned char byte;
typedef unsigned long long wide;
typedef union { float f; u v; } F;
typedef union { double d; wide v; } D;
typedef void (*entry)(void);
extern entry ctors[], ctors_end[];
extern byte scratch[], scratch_limit[], stack_top[], ram_end[], empty_vtable[];
extern void empty_callback(void), _Z5setupv(void), _Z4loopv(void);
extern void translated(u *,u,u);
extern const u r2r_symbols[];
extern void *memcpy(void *,const void *,u),*memmove(void *,const void *,u),*memset(void *,int,u);
extern u strlen(const char *);
enum Kind {dev_zero,dev_yes,dev_ready,dev_wifi,dev_role,dev_heap,dev_time,dev_queue,
 dev_client,dev_camera,dev_string,dev_endpoint,dev_zigbee,dev_hook,dev_tensor,
 dev_clock,dev_available,dev_read,dev_stop,dev_multi,dev_get,dev_uart,dev_pulse,dev_epoch,dev_utc,dev_date,dev_sync,dev_mac};
struct Decl {u valid,n,behavior,output;byte widths[16];};
struct View {u id,n;};
#include "devices.h"
static u port_mode,remaining,reading,callback_state[128];
#ifdef LOOPBACK
extern void _Z17onReceiveFunctionv(void);
#endif
static u profile,calls,local_top,hi,used,params[16],
#ifndef R2R_C3
    out[170000],
#endif
    state[128],allocs;
static u fake[256],storage[256],pool[128][256];
static byte zeros[2048];

#ifdef R2R_C3
#include "c3/serial.h"
#else
__attribute__((noreturn)) static void finish(u status){
    u sent=0;
    while(sent<used*4){
        register int a0 asm("a0")=1;
        register u a1 asm("a1")=(u)out+sent;
        register u a2 asm("a2")=used*4-sent;
        register u a7 asm("a7")=64;
        asm volatile("ecall":"+r"(a0):"r"(a1),"r"(a2),"r"(a7):"memory");
        if(a0<=0){status=96;break;}
        sent+=a0;
    }
    register u a0 asm("a0")=status;
    register u a7 asm("a7")=93;
    asm volatile("ecall"::"r"(a0),"r"(a7):"memory");
    __builtin_unreachable();
}
static void emit(u x){
    if(used>=sizeof out/4)finish(95);
    out[used++]=x;
}
#endif
static void require(int ok,u err){
    if(!ok)finish(err);
}
static u normalize(u x){
    return x>=(u)scratch && x<(u)stack_top?0xfefefefeu:x;
}
static void bytes(u ptr,u n,int normalize_words){
    emit(n);
    for(u j=0;j<n;j+=4){
        u w=0;
        for(u k=0;k<4 && j+k<n;k++)w|=(u)((byte *)ptr)[j+k]<<(8*k);
        emit(normalize_words?normalize(w):w);
    }
}
static void checkpoint(u id){
    emit(2);emit(id);
    emit(sizeof views/sizeof *views);
    for(u j=0;j<sizeof views/sizeof *views;j++){
        emit(views[j].id);
        bytes(r2r_symbols[views[j].id],views[j].n,1);
    }
}
static u model(u k,u *a){
    switch(k){
#ifdef WALLCLOCK
    // A fixed Monday at 00:00 UTC with a modeled synchronization delay.
    static u pending;
    case dev_sync:pending=profile==2?4:2;return 0;
    case dev_epoch:{
        u now=pending?0:1704067200u;
        if(pending)pending--;
        if(a[0])*(wide *)a[0]=now;
        return now;}
    case dev_utc:{
        require(*(wide *)a[0]==1704067200u,57);
        u *t=(u*)a[1];memset(t,0,36);t[3]=1;t[5]=124;t[6]=1;
        return a[1];}
    case dev_date:return (u)"Mon Jan  1 00:00:00 2024\n";
#endif
#ifdef STATION_MAC
    case dev_mac:{
        byte *mac=(byte*)a[1];
        mac[0]=2;mac[1]=0;mac[2]=0;
        mac[3]=0x12;mac[4]=0x34;mac[5]=0x50+profile;
        return a[1];}
#endif
    case dev_zero:return 0;
    case dev_yes:return 1;
    case dev_ready:return profile!=1 && (profile!=3 || calls>16);
    case dev_wifi:return 3;
    case dev_role:return 2;
    case dev_multi:return profile==1?0:3;
    case dev_get:return profile==2?0xffffffffu:profile==3?404:200;
    case dev_heap:require(allocs<128,35);return (u)pool[allocs++];
    case dev_time:return calls*4096;
    case dev_queue:return (u)fake;
    case dev_client:*(u *)a[0]=(u)empty_vtable;return 0;
    case dev_camera:fake[16]=(u)empty_callback;return (u)fake;
    case dev_string:{
        u *s=(u *)a[0];s[0]=(u)zeros;s[1]=0;s[2]=0;s[3]=0;return 0;}
    case dev_tensor:
        fake[0]=(u)storage;fake[1]=(u)storage;fake[2]=0x3f800000;fake[4]=(u)storage;
        return (u)fake;
    case dev_endpoint:{
        byte *e=(byte *)a[1];e[48]=1;
        u *p=(u *)(e+52);p[0]=p[1]=(u)fake;p[2]=1;
        fake[0]=fake[1]=(u)p;fake[2]=(u)(fake+4);fake[4]=1+(42<<16);
        return 1;}
    case dev_zigbee:((byte*)a[0])[117]=1;return 1;
    case dev_hook:{
        u *first=(u *)a[0],*last=(u *)a[1],*prev=(u *)last[1];
        first[0]=(u)last;first[1]=(u)prev;prev[0]=(u)first;last[1]=(u)first;return 0;}
    case dev_clock:{
        u *t=(u*)a[0];memset(t,0,36);t[3]=1;t[5]=126;return 1;}
    case dev_available:return remaining;
    case dev_read:
        if(!remaining)return 0xffffffffu;
        remaining--;return *(byte*)reading++;
    case dev_uart:
#ifdef LOOPBACK
        reading=a[1];remaining=a[2];
        if(port_mode)translated(callback_state,3,0);
        else _Z17onReceiveFunctionv();
        require(remaining==0,56);
#endif
        return a[2];
    case dev_pulse:return 1;
    case dev_stop:return 0;
    default:finish(42);
    }
}
wide service(u id,const u *args){
    require(id<COUNT && ports[id].valid,30);
    const struct Decl *p=ports+id;
    u data[16]={0};
    if(calls==2048){emit(3);emit(COUNT+1);finish(0);}
    calls++;
    emit(1);emit(id);emit(p->n);
    for(u i=0;i<p->n;i++){
        u bits=p->widths[i];
        data[i]=bits==32?args[i]:args[i]&((1u<<bits)-1);
        emit(normalize(data[i]));
    }
    if(p->behavior==dev_uart || p->behavior==dev_pulse){
        u n=data[2]*(p->behavior==dev_pulse?4:1);
        require(n<=16384,37);
        bytes(data[1],n,0);
    }else emit(0);
    // Emit the response after a nested callback. The return tag is separate.
    if(p->output)memset((void*)data[0],0,p->output);
    u result=model(p->behavior,data);
    emit(4);emit(id);
#ifdef STATION_MAC
    if(p->behavior==dev_mac){
        require(result==data[1],59);
        emit(normalize(result));
    }else
#endif
#ifdef WALLCLOCK
    if(p->behavior==dev_utc){
        require(result==data[1],58);
        emit(normalize(result));
    }else
#endif
    emit(result);
    if(p->behavior==dev_stop){
        checkpoint(10);emit(3);emit(id+1);finish(0);
    }
    return result;
}
static wide fp(u op,u type){
    u src=type>>8,dst=type&255;
    F x={.v=params[0]},y={.v=params[1]};
    D a={.v=(wide)params[0]|((wide)params[1]<<32)};
    D b={.v=(wide)params[2]|((wide)params[3]<<32)};
    if(op==0){
        if(dst==64)return (D){.d=(double)x.v}.v;
        return (F){.f=(float)x.v}.v;
    }
    if(op==1){
        if(dst==64)return (D){.d=(double)(int)x.v}.v;
        return (F){.f=(float)(int)x.v}.v;
    }
    if(op==2)return src==64?(u)a.d:(u)x.f;
    if(op==3)return src==64?(u)(int)a.d:(u)(int)x.f;
    if(op==8)return (D){.d=(double)x.f}.v;
    require(op>=4&&op<=7,46);
    if(src==64)return (D){.d=op==4?a.d*b.d:op==5?a.d/b.d:op==6?a.d-b.d:a.d+b.d}.v;
    return (F){.f=op==4?x.f*y.f:op==5?x.f/y.f:op==6?x.f-y.f:x.f+y.f}.v;
}
static void access_ok(u x,u n,u lo){
    require(n==1||n==2||n==4,41);
#ifdef R2R_C3
    require(x>=0x3fc90000,49);
#endif
    require(x>=lo && (x<=(u)ram_end-n || (x>=(u)scratch && x<=local_top-n)),40);
}
u operation(u cmd,u x,u y){
    wide result;
    switch(cmd){
    case 1: require(x<COUNT,32);return r2r_symbols[x];
    case 2:{
        require(y && !(y&(y-1)) && y<=256,33);
        u v=(local_top+y-1)&(0-y);
        require(x<=(u)scratch_limit-v && v<=(u)scratch_limit,34);
        local_top=v+x;memset((void *)v,0,x);return v;}
    case 3:return local_top;
    case 4:require(x>=(u)scratch && x<=local_top,36);local_top=x;return 0;
    case 5:return hi;
    case 6:require(x<16,38);params[x]=y;return 0;
    case 21:
        if(x==(u)empty_callback)return 0;
        for(u j=0;j<COUNT;j++)if(ports[j].valid && r2r_symbols[j]==x){x=j;goto invoke;}
        finish(39);
    case 7:
    invoke:
        require(x<COUNT && ports[x].n==y,44);
        result=service(x,params);break;
    case 8:{
        access_ok(x,y,65536);
        u v=0;for(u i=0;i<y;i++)v|=(u)((byte*)x)[i]<<(8*i);
        return v;}
    case 11:case 12:case 14:
        access_ok(x,cmd-10,0x100000);
        for(u i=0;i<cmd-10;i++)((byte*)x)[i]=(byte)(y>>(8*i));
        return 0;
    case 20:{
        void *dst=(void *)params[0];void *src=(void *)params[1];u n=params[2];
        if(x==0)return (u)memcpy(dst,src,n);
        if(x==1)return (u)memmove(dst,src,n);
        if(x==2)return (u)memset(dst,(u)src,n);
        if(x==3)return strlen(dst);
        finish(43);}
    case 22:result=fp(x,y);break;
    default:finish(45);
    }
    hi=result>>32;return (u)result;
}
void run(const char *mode){
#ifdef R2R_C3
    begin();
#endif
    port_mode=mode[0]=='p';
#ifdef SERIAL_ONE
    *(u *)r2r_symbols[SERIAL_ONE]=(u)empty_vtable;
#endif
    profile=mode[1]-'0';
    local_top=(u)scratch;
    for(u phase=0;phase<4;phase++){
        if(mode[0]=='p')translated(state,phase<3?phase:2,0);
        else if(!phase){for(entry *p=ctors;p<ctors_end;p++)(*p)();}
        else if(phase==1)_Z5setupv();
        else _Z4loopv();
        require(local_top==(u)scratch,48);
        checkpoint(phase);
    }
    emit(3);emit(0);finish(0);
}
