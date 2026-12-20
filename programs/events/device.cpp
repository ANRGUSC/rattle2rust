#include "sketch.h"
// Freestanding sketch interfaces, also executable as an independent host oracle.
#ifdef HOST
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#else
using uint8_t = unsigned char;
#endif
using u=unsigned;
#ifdef HOST
u reset0,reset1;
void unexpected(){std::abort();}
u operation(u n,u a=0,u b=0){
  u response=n==1000?(a==0?reset0:reset1):0;
  std::printf(" %u %u %u %u",n,a,b,response);
  return response;
}
#else
extern "C" u operation(u,u=0,u=0);
extern "C" void unexpected();
#endif
u id(const char *p){
  u n=2166136261u;
  while(*p)n=(n^static_cast<unsigned char>(*p++))*16777619u;
  return n;
}
struct Console{
  void begin(u baud){operation(1,baud);}
  void println(const char*s){operation(960,id(s));}
  void printf(const char*f,int x){operation(962,id(f),x);}
  void printf(const char*f,int x,const char*s){
    operation(963,id(f),x);operation(964,id(s));
  }
} Serial;
void delay(u n){operation(2,n);}
#if SKETCH==16
#define CONFIG_IDF_TARGET_ESP32C3 1
constexpr u ESP_PD_DOMAIN_RC_FAST=1, ESP_PD_OPTION_OFF=0;
int rtc_get_reset_reason(int cpu){return int(operation(1000,cpu));}
void esp_sleep_pd_config(u domain,u state){operation(1001,domain,state);}
void esp_deep_sleep(u duration){operation(1002,duration);}
#elif SKETCH==18
#define ARDUINO_ISR_ATTR
void LED_FADE_ISR();
void ledcAttach(u pin,u hz,u width){operation(1003,pin,(hz<<8)|width);}
void ledcSetGammaTable(const float *tbl,u count){
  operation(1004,count);
  for(u i=0;i<count;i++){
    u raw;
    __builtin_memcpy(&raw,tbl+i,4);
    operation(1005,i,raw);
  }
}
void ledcFadeGamma(u pin,u from,u to,u ms){
  operation(1006,pin,ms);operation(1007,from,to);
}
void ledcFadeGammaWithInterrupt(u pin,u from,u to,u ms,void (*cb)()){
  if(cb!=LED_FADE_ISR)unexpected();
  operation(1008,pin,ms);operation(1007,from,to);
}
#elif SKETCH==28
using sr_event_t=int;
void onSrEvent(int,int,int);
enum {LOW=0,HIGH=1,OUTPUT=3,I2S_MODE_STD=0,I2S_DATA_BIT_WIDTH_16BIT=16,
      I2S_SLOT_MODE_STEREO=2,SR_CHANNELS_STEREO=2,SR_MODE_WAKEWORD=0,
      SR_MODE_COMMAND=1,SR_EVENT_WAKEWORD=0,SR_EVENT_WAKEWORD_CHANNEL=1,
      SR_EVENT_TIMEOUT=2,SR_EVENT_COMMAND=3};
struct sr_cmd_t{int command;const char *str;const char *phonetic;};
void pinMode(u pin,u mode){operation(841,pin,mode);}
void digitalWrite(u pin,u v){operation(1010,pin,v);}
struct I2SClass{
  void setPins(int a,int b,int c,int d){operation(1011,a,b);operation(1012,c,d);}
  void setTimeout(u ms){operation(1013,ms);}
  void begin(u type,u rate,u width,u slots){
    operation(1014,type,rate);operation(1016,width,slots);
  }
};
struct Recognition{
  void setMode(u m){operation(1017,m);}
  void onEvent(void (*cb)(int,int,int)){
    if(cb!=onSrEvent)unexpected();
    operation(1015);
  }
  void begin(I2SClass&,const sr_cmd_t* table,u n,u channels,u mode){
    operation(1018,n,(channels<<16)|mode);
    for(u i=0;i<n;i++){
      operation(1019,i,table[i].command);
      operation(1020,id(table[i].str),id(table[i].phonetic));
    }
  }
} ESP_SR;
#endif
#include "source.ino"
#if SKETCH==28
#include "callbacks.h"
#endif
#ifdef HOST
int main(){
  u code,arg;
  while(std::scanf("%u%u%u%u",&code,&arg,&reset0,&reset1)==4){
    if(code==0)setup();
    else if(code==1)loop();
#if SKETCH==18
    else if(code==2 && !arg)LED_FADE_ISR();
#elif SKETCH==28
    else if(code==2 && arg<sizeof(callbacks)/sizeof(*callbacks))callbacks[arg]();
#endif
    else unexpected();
#if SKETCH==18
    std::printf("|%u %u\n",u(fade_ended),u(fade_in));
#else
    std::printf("|0 0\n");
#endif
  }
}
#endif
