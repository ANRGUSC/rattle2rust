// The C++ harness checks the exact message selected before emitting a label.
#include <cassert>
#include <cstdio>
#include <string>
#include <cstdint>
#include <cstring>
using u=uint32_t;
#define RTC_DATA_ATTR
enum { ESP_SLEEP_WAKEUP_EXT0=2, ESP_SLEEP_WAKEUP_EXT1, ESP_SLEEP_WAKEUP_TIMER,
       ESP_SLEEP_WAKEUP_TOUCHPAD, ESP_SLEEP_WAKEUP_ULP,
       T3=3, TOUCH_PAD_MAX=15, GPIO_NUM_33=33 };
using esp_sleep_wakeup_cause_t=u;
using touch_pad_t=u;
struct String:std::string {String(int n):std::string(std::to_string(n)){}};
u cause,pad;
u op(u code,u a=0,u b=0,u ret=0) {
  printf(" %u %u %u %u",code,a,b,ret);
  return ret;
}
void delay(u t){op(2,t);}
struct Console {
  void begin(u rate){op(1,rate);}
  void flush(){op(915);}
  void println(const std::string &s){
    if(s.find("Boot number: ")==0) {
      int n=std::stoi(s.substr(13));
      assert(s=="Boot number: "+std::to_string(n)); op(900,n);return;
    }
    if(s=="Setup ESP32 to sleep for every 5 Seconds"){op(908,5);return;}
    const char *texts[]={"Wakeup caused by external signal using RTC_IO",
      "Wakeup caused by external signal using RTC_CNTL","Wakeup caused by timer",
      "Wakeup caused by touchpad","Wakeup caused by ULP program",
      "Going to sleep now","Wakeup not by touchpad"};
    for(u i=0;i<7;i++)if(s==texts[i]){op(902,i+2);return;}
    assert(false);
  }
  void printf(const char *fmt,u arg){
    if(!strcmp(fmt,"Touch detected on GPIO %d\n"))op(904,arg);
    else {assert(!strcmp(fmt,"Wakeup was not caused by deep sleep: %d\n"));op(905,arg);}
  }
} Serial;
u esp_sleep_get_wakeup_cause(){return op(901,0,0,cause);}
u esp_sleep_get_touchpad_wakeup_status(){return op(903,0,0,pad);}
void touchSleepWakeUpEnable(u p,u t){op(906,p,t);}
void esp_sleep_enable_timer_wakeup(uint64_t n){assert(n<=UINT32_MAX);op(907,n);}
void esp_sleep_enable_ext0_wakeup(u p,u value){op(909,p,value);}
void rtc_gpio_pullup_dis(u p){op(910,p);}
void rtc_gpio_pulldown_en(u p){op(911,p);}
struct Sleep {};
[[noreturn]] void esp_deep_sleep_start(){op(912);throw Sleep{};}
#include "source.ino"
int main(){
  int prior;
  while(scanf("%d%u%u",&prior,&cause,&pad)==3){
    bootCount=prior;
    try {setup();assert(false);} catch(Sleep&){}
    printf(" | %d\n",bootCount);
  }
}
