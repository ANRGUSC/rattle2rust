// Both the host oracle and the cross-compiled observer include the pinned
// sketch. All symbols of a submission are visible before the driver replies.
#ifdef HOST
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#else
using uint8_t = unsigned char;
#endif
using u = unsigned;
constexpr u HIGH=1, LOW=0, RMT_TX_MODE=1, RMT_MEM_NUM_BLOCKS_1=1;
constexpr u RMT_WAIT_FOR_EVER=0xffffffff;
struct rmt_data_t {u duration0,level0,duration1,level1;};
#define RMT_SYMBOLS_OF(x) (sizeof(x)/sizeof(rmt_data_t))
#ifdef HOST
static unsigned mode, ticks, freq=160, cycle;
void unexpected(){std::abort();}
u operation(u code,u x=0,u y=0){
  u r=0;
  switch(code){
    case 970: r=!(mode&1);break;
    case 974:case 975:case 976: r=!(mode&2);ticks=mode%4;break;
    case 977: r=ticks==0; if(ticks) --ticks;break;
    case 980:r=freq;break;
    case 981:r=40;break;
    case 982:r=80000000;break;
    case 983:if(!(mode&1))freq=x;cycle=(cycle+1)%6;break;
  }
  std::printf(" %u %u %u %u",code,x,y,r);
  return r;
}
#else
extern "C" u operation(u,u=0,u=0);
extern "C" void unexpected();
#endif

static u tag(const char *s){
  u v=2166136261u;
  while(*s) v=(v ^ static_cast<unsigned char>(*s++))*16777619u;
  return v;
}
struct SerialPort {
  void begin(u n){operation(1,n);}
  void println(const char *s){operation(960,tag(s));}
  void flush(){operation(961);}
  void printf(const char *s,u v){operation(962,tag(s),v);}
  void printf(const char *s,u v,const char *state){
    operation(963,tag(s),v);operation(964,tag(state));
  }
  void updateBaudRate(u n){operation(965,n);}
} Serial;
void delay(u t){operation(2,t);}
bool rmtInit(u pin,u mode,u blocks,u hz){
  if(mode!=RMT_TX_MODE || blocks!=1)unexpected();
  return operation(970,pin,hz);
}
void rmtSetEOT(u pin,u value){operation(971,pin,value);}
static bool submit(u op,u p,const rmt_data_t *x,u n,u wait){
  operation(972,p,n);
  for(u i=0;i<n;i++){
    auto t=x[i];
    if(t.duration0>=32768||t.duration1>=32768||t.level0>1||t.level1>1)unexpected();
    operation(973,t.duration0+(t.level0<<15),t.duration1+(t.level1<<15));
  }
  return operation(op,p,wait);
}
bool rmtWrite(u p,const rmt_data_t *x,u n,u wait){return submit(974,p,x,n,wait);}
bool rmtWriteLooping(u p,const rmt_data_t *x,u n){return submit(975,p,x,n,0);}
bool rmtWriteAsync(u p,const rmt_data_t *x,u n){return submit(976,p,x,n,0);}
bool rmtTransmitCompleted(u p){return operation(977,p);}
u getCpuFrequencyMhz(){return operation(980);}
u getXtalFrequencyMhz(){return operation(981);}
u getApbFrequency(){return operation(982);}
void setCpuFrequencyMhz(u x){operation(983,x);}
void rgbLedWrite(uint8_t pin,uint8_t r,uint8_t g,uint8_t b){
  operation(984,pin,(u(r)<<16)|(u(g)<<8)|b);
}
#include "source.ino"

#ifdef HOST
int main(int argc,char **argv){
  if(argc!=2)return 1;
  mode=std::atoi(argv[1]);
  for(u i=0;i<14;i++){
    if(i==0)setup();else loop();
    std::printf("|%u\n",cycle);
  }
}
#endif
