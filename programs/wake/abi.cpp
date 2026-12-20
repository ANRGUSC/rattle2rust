// Freestanding RV32 fixture for the observable effects of one wakeup.
// Unrecognized text is an extra call that the IR reader must reject.
using u = unsigned;
static_assert(sizeof(int)==4);
using esp_sleep_wakeup_cause_t = u;
using touch_pad_t = u;
#define RTC_DATA_ATTR
enum { ESP_SLEEP_WAKEUP_EXT0=2, ESP_SLEEP_WAKEUP_EXT1, ESP_SLEEP_WAKEUP_TIMER,
       ESP_SLEEP_WAKEUP_TOUCHPAD, ESP_SLEEP_WAKEUP_ULP,
       T3=3, TOUCH_PAD_MAX=15, GPIO_NUM_33=33 };
extern "C" u operation(u, u, u);
extern "C" void unexpected();
extern "C" [[noreturn]] void sleep_now();
#pragma clang attribute push (__attribute__((always_inline)), apply_to=function)
struct String {
  int value;
  explicit String(int x) : value(x) {}
};
struct Message { const char *start; int value; const char *end; };
inline Message operator+(const char *s, String a){ return {s,a.value,""}; }
inline Message operator+(Message m, const char *s){ return {m.start,m.value,s}; }
struct Console {
  void begin(u rate) { operation(1,rate,0); }
  void flush() { operation(915,0,0); }
  __attribute__((always_inline)) void println(Message m) {
    if (!__builtin_strcmp(m.start,"Boot number: ") && !*m.end) operation(900,m.value,0);
    else if (!__builtin_strcmp(m.start,"Setup ESP32 to sleep for every ") &&
             !__builtin_strcmp(m.end," Seconds")) operation(908,m.value,0);
    else unexpected();
  }
  void println(const char *s) {
    if (!__builtin_strcmp(s,"Wakeup caused by external signal using RTC_IO")) operation(902,2,0);
    else if (!__builtin_strcmp(s,"Wakeup caused by external signal using RTC_CNTL")) operation(902,3,0);
    else if (!__builtin_strcmp(s,"Wakeup caused by timer")) operation(902,4,0);
    else if (!__builtin_strcmp(s,"Wakeup caused by touchpad")) operation(902,5,0);
    else if (!__builtin_strcmp(s,"Wakeup caused by ULP program")) operation(902,6,0);
    else if (!__builtin_strcmp(s,"Going to sleep now")) operation(902,7,0);
    else if (!__builtin_strcmp(s,"Wakeup not by touchpad")) operation(902,8,0);
    else unexpected();
  }
  void printf(const char *s,u v) {
    if (!__builtin_strcmp(s,"Touch detected on GPIO %d\n")) operation(904,v,0);
    else if (!__builtin_strcmp(s,"Wakeup was not caused by deep sleep: %d\n")) operation(905,v,0);
    else unexpected();
  }
} Serial;
inline void delay(u t){operation(2,t,0);}
inline u esp_sleep_get_wakeup_cause(){return operation(901,0,0);}
inline u esp_sleep_get_touchpad_wakeup_status(){return operation(903,0,0);}
inline void touchSleepWakeUpEnable(u p,u t){operation(906,p,t);}
inline void esp_sleep_enable_timer_wakeup(unsigned long long t){
  if (t>4294967295ULL) unexpected();
  operation(907,t,0);
}
inline void esp_sleep_enable_ext0_wakeup(u p,u v){operation(909,p,v);}
inline void rtc_gpio_pullup_dis(u p){operation(910,p,0);}
inline void rtc_gpio_pulldown_en(u p){operation(911,p,0);}
[[noreturn]] inline void esp_deep_sleep_start(){sleep_now();}
#include "source.ino"
#pragma clang attribute pop
