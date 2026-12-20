// Freestanding call interface for the ten event-driven examples.
using u = unsigned;
using byte = unsigned char;
constexpr u T1=1, T2=2, T3=3, HIGH=1, LOW=0, SS=4, INPUT_PULLUP=2, WIFI_STA=1,
  WL_CONNECTED=3, CONSUMER_CONTROL_VOLUME_INCREMENT=233;
#define ARDUINO_USB_MODE 0
#define CONFIG_BT_ENABLED 1
#define CONFIG_BLUEDROID_ENABLED 1
#define CONFIG_BT_SPP_ENABLED 1
#define INLINE inline __attribute__((always_inline))

extern "C" u operation(u, u=0, u=0);
extern "C" void attach(u,u,void(*)());
extern "C" void unexpected();

INLINE void delay(u t){operation(2,t);}
INLINE void pinMode(u p,u m){operation(841,p,m);}
INLINE void digitalWrite(u p,u v){if(p!=SS)unexpected();operation(832,v);}
INLINE int digitalRead(u p){return operation(844,p);}
INLINE void touchAttachInterrupt(u p,void (*fn)(),u t){attach(p,t,fn);}
INLINE void touchInterruptSetThresholdDirection(bool v){operation(815,v);}
INLINE bool touchInterruptGetLastStatus(u p){return operation(814,p);}
INLINE u touchRead(u p){return operation(812,p);}
struct String {
  const char *s;
  constexpr String(const char *p):s(p){}
  const char *c_str() const {return s;}
};
struct Role{u value;};
struct SerialPort {
  u id;
  void begin(u b){operation(1,b);}
  int available(){return operation(822,id);}
  int read(){return operation(823,id);}
  void write(byte b){operation(824,id,b);}
  void println(u v){operation(TOUCH ? 811 : 831,v);}
  void println(Role v){operation(851,v.value);}
  INLINE void println(const char *s){
#define MSG(text,op,k) if(!__builtin_strcmp(s,text)){operation(op,k);return;}
    MSG("ESP32 Touch Test",810,0)
    MSG("ESP32 Touch Interrupt Test",810,1)
    MSG("Touch 1 detected",810,2)
    MSG("Touch 2 detected",810,3)
    MSG("\n ESP32 Touch Interrupt Test\n",810,4)
    MSG(" --- T1 Touched",810,5)
    MSG(" --- T1 Released",810,6)
    MSG(" --- T2 Touched",810,7)
    MSG(" --- T2 Released",810,8)
    MSG("  ---- Touch was Pressed",810,9)
    MSG("  ---- Touch was Released",810,10)
    MSG("",837,1)
    MSG("WiFi connected",837,2)
    MSG("=========================================",837,3)
    MSG("OpenThread CLI started - type 'help' for a list of commands.",837,5)
    unexpected();
  }
  INLINE void print(const char *s){
    MSG(".",837,0)
    MSG("Thread Node State: ",837,4)
    unexpected();
  }
  INLINE void printf(const char *fmt,u n){
    if(__builtin_strcmp(fmt,"T2 pin2 = %d \n")) unexpected();
    operation(816,n);
  }
  INLINE void printf(const char *fmt,const char *s){
    if(!__builtin_strcmp(fmt,"ESP Insights enabled Node ID %s\n"))operation(840,1);
    else if(!__builtin_strcmp(fmt,"The device with name \"%s\" is started.\nNow you can pair it with Bluetooth!\n"))
      operation(854,reinterpret_cast<u>(s));
    else unexpected();
  }
} Serial{0};
struct BluetoothSerial : SerialPort {
  constexpr BluetoothSerial() : SerialPort{1} {}
  void begin(String name){operation(853,reinterpret_cast<u>(name.s));}
};
struct WireBus {
  void begin(){operation(820);}
  void beginTransmission(u addr){operation(825,addr);}
  void write(u v){operation(826,v);}
  void endTransmission(){operation(827);}
  void requestFrom(u addr,u n){operation(828,addr,n);}
  u available(){return operation(829);}
  u read(){return operation(830);}
} Wire;
struct SpiBus {
  void begin(){operation(821);}
  byte transfer(byte b){return operation(833,b);}
} SPI;
struct Thread {
  void begin(bool start=true){operation(847,start);}
  void otPrintNetworkInformation(SerialPort &){operation(849);}
  Role otGetStringDeviceRole(){return {operation(850)};}
} OThread;
struct Cli {
  void begin(){operation(848);}
  void startConsole(SerialPort &){operation(852);}
} OThreadCLI;
struct Wifi {
  void mode(u v){operation(834,v);}
  void begin(const char *,const char *){operation(835);}
  u status(){return operation(836);}
} WiFi;
struct Monitor {
  bool begin(const char *){return operation(838);}
  const char *nodeID(){operation(839);return "node";}
} Insights;
struct USBHIDConsumerControl {
  void begin(){operation(842);}
  void press(u key){operation(845,key);}
  void release(){operation(846);}
};
struct Device {void begin(){operation(843);}} USB;
#include "source.ino"
