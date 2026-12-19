#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cassert>
using byte=uint8_t;
using u=uint32_t;
static u seed,cycleNo;
static u emit(u op,u a=0,u b=0,u value=0){
    u fields[]={op,a,b,value};
    assert(fwrite(fields,4,4,stdout)==4);
    return value;
}
void delay(u ms){emit(2,ms);}
struct Console {
 void begin(u baud){emit(1,baud);}
 void setDebugOutput(bool flag){emit(4,flag);}
 void printf(const char* format,u a){
    const char* formats[]={"","ADC analog value = %d\n","ADC millivolts value = %d\n","Arduino Stack was set to %d bytes","\nSetup() - Free Stack Space: %d","\nLoop() - Free Stack Space: %d","This chip has %d cores\n","Current counter value: %u\n","I2C device found at address 0x%02X\n","endTransmission: %u\n","requestFrom: %u\n","onReceive[%d]: ","\nADC PIN %d data:","\n   Avg raw value = %d","\n   Avg millivolts value = %d"};
    for(u i=1;i<sizeof formats/sizeof *formats;i++)if(!strcmp(format,formats[i])){emit(3,i,a);return;}
    abort();
 }
 void printf(const char* f,u a,u b){assert(!strcmp(f,"Error %d at address 0x%02X\n"));emit(5,a,b);}
 void printf(const char* f,const char* m,u b){assert(!strcmp(f,"ESP32 Chip model = %s Rev %d\n")&&!strcmp(m,"C3"));emit(6,3,b);}
 void println(){emit(7);}
 void println(u n){emit(8,n);}
 void println(const char* msg){
   const char* names[]={"","Scanning for I2C devices ...","No I2C devices found","onRequest","Restarting in 10 seconds...","Error occurred during reading data. Set Core Debug Level to error or lower for more information.","start...","failed to initialize EEPROM"," bytes read from Flash . Values are:","writing random n. in memory"," bytes written on Flash . Values are:","----------------------------------","Starting SoftAP with FTM Responder support"};
   for(u i=1;i<sizeof names/sizeof *names;i++)if(!strcmp(msg,names[i])){emit(9,i);return;}
   abort();
 }
 void print(const char* msg){if(!strcmp(msg," "))emit(56);else{assert(!strcmp(msg,"Chip ID: "));emit(13);}}
 void print(u n){emit(57,n);}
 void write(u n){emit(14,n);}
} Serial;
void analogReadResolution(u n){emit(10,n);}
u analogRead(u p){return emit(11,p,0,(seed*4095+cycleNo*41)&4095);}
u analogReadMilliVolts(u p){return emit(12,p,0,(seed*31+cycleNo*9)%3301);}
#define SET_LOOP_TASK_STACK_SIZE(n) unsigned getArduinoLoopTaskStackSize(){return n;}
u uxTaskGetStackHighWaterMark(void*){return emit(15,0,0,13000-17*seed-cycleNo);}
struct System {
 uint64_t getEfuseMac(){return uint64_t(emit(16,0,0,(0x123456u*seed)&0xffffff))<<24;}
 const char* getChipModel(){return "C3";}
 u getChipRevision(){return emit(17,0,0,seed);}
 u getChipCores(){return emit(18,0,0,1);}
 void restart(){emit(23);}
} ESP;
static u persisted=0xfffffffd;
struct Preferences{
 void begin(const char* ns,bool ro){assert(!strcmp(ns,"my-app")&&!ro);emit(19);}
 u getUInt(const char* key,u d){assert(!strcmp(key,"counter")&&!d);return emit(20,0,0,persisted);}
 void putUInt(const char* key,u n){assert(!strcmp(key,"counter"));persisted=n;emit(21,n);}
 void end(){emit(22);}
};
struct Bus{
 u address,left;
 void (*receive)(int);void (*request)();
 void begin(u a=0){emit(24,a);}
 void beginTransmission(u a){address=a;emit(25,a);}
 byte endTransmission(bool stop=true){return emit(26,stop,0,!seed?2:(address+cycleNo)%17==0?0:address%31==0?4:2);}
 void printf(const char* fmt,u n){assert(!strcmp(fmt,"Hello World! %lu"));emit(27,n);}
 byte requestFrom(u a,u n){return emit(28,a,n,(seed*4+cycleNo)%17);}
 void readBytes(byte* dst,u n){for(u j=0;j<n;j++)dst[j]=emit(29,j,0,(j*7+seed)&255);}
 void onReceive(void (*f)(int)){receive=f;emit(31,2);}
 void onRequest(void (*f)()){request=f;emit(31,3);}
 u available(){return emit(32,0,0,left);}
 u read(){assert(left);return emit(33,0,0,(seed+--left)&255);}
 void print(u n){emit(34,n);}
 void print(const char* msg){assert(!strcmp(msg," Packets."));emit(35);}
} Wire;
void log_print_buf(byte* p,u n){for(u j=0;j<n;j++)emit(30,p[j]);}
#define OUTPUT 1
#define LOW 0
#define INPUT_PULLUP 2
static u pins[32];
void pinMode(u p,u mode){emit(36,p,mode);}
void digitalWrite(u p,u v){pins[p]=v;emit(37,p,v);}
u digitalRead(u p){return emit(38,p,0,pins[p]);}
struct Ticker{
 static inline u next;
 u id=next++;
 void (*cb)()=nullptr;
 void (*cbchar)(char)=nullptr;
 char param=0;
 void attach_ms(u ms,void(*fn)()){cb=fn;emit(39,id,ms);}
 void attach_ms(u ms,void(*fn)(char),char v){cbchar=fn;param=v;emit(40,id,(ms<<8)|byte(v));}
 void attach(float seconds,void(*fn)()){attach_ms(u(seconds*1000+0.5f),fn);}
 void once(float seconds,void(*fn)()){cb=fn;emit(41,id,u(seconds*1000+0.5f));}
 void detach(){cb=nullptr;emit(42,id);}
 void fire(){emit(0,id+2);if(cb)cb();else if(cbchar)cbchar(param);else abort();}
};
#define ARDUINO_ISR_ATTR
#define ADC_11db 11
struct adc_continuous_data_t {u pin,avg_read_raw,avg_read_mvolts;};
static adc_continuous_data_t adcdata[4];
static void (*adc_callback)();
void analogContinuousSetWidth(u w){emit(43,w);}
void analogContinuousSetAtten(u a){emit(44,a);}
void analogContinuous(byte* pins,u count,u samples,u rate,void(*callback)()){
 assert(count==4);
 adc_callback=callback;
 for(u j=0;j<count;j++){assert(pins[j]==j+1);adcdata[j].pin=pins[j];}
 emit(45,samples,rate);
}
void analogContinuousStart(){emit(46);}
void analogContinuousStop(){emit(47);}
bool analogContinuousRead(adc_continuous_data_t** out,u wait){
 if(!emit(48,wait,0,(seed+cycleNo)%2))return false;
 for(u j=0;j<4;j++){
    adcdata[j].avg_read_raw=emit(49,j,0,(seed*713+cycleNo*49+j*103)&4095);
    adcdata[j].avg_read_mvolts=emit(50,j,0,(seed*333+cycleNo*74+j*211)%3301);
 }
 *out=adcdata;return true;
}
struct Storage{
 byte data[64];
 bool begin(u n){return emit(51,n,0,seed!=0);}
 byte read(u i){return emit(52,i,0,data[i]);}
 void write(u i,u b){data[i]=b;emit(53,i,b);}
 void commit(){emit(54);}
} EEPROM;
long random(long n){return emit(55,n,0,(seed*913+cycleNo*571)%n);}
struct WifiStub{
 void softAP(const char* name,const char* pass,u channel,u hidden,u clients,bool ftm){
    assert(strlen(name)>0&&strlen(pass)>0&&!hidden&&ftm);
    emit(58,channel,clients);
 }
} WiFi;
