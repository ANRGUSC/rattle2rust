// Run the original and the port in separate task pairs on single-core FreeRTOS.
// The UART source, delivered chunk sizes and end-of-test barrier are controlled.
#include "freertos/FreeRTOS.h"
#include "freertos/queue.h"
#include "freertos/task.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>

using u = uint32_t;
#define REQUIRE(x) do { if (!(x)) { printf("FAIL %d\n", __LINE__); abort(); } } while (0)
extern "C" void r2r_event(u *, u, u);

struct Packet {
    uint8_t data[64], n;
};
static_assert(sizeof(Packet)==65);
struct Result {
    Packet packets[24], visible[24];
    u consumed, sent, count, echoed, idle, full, peak, waits, polls;
};
static Result result, baseline;
static Packet tx, rx;
static TaskHandle_t supervisor, producer, consumer;
static QueueHandle_t channel;
static u size, seed, burst;
static bool saturate;
static u mainState[128], writer[128], reader[128];

static void create_channel(u n,u bytes) {
    REQUIRE(n == 10 && bytes == sizeof(Packet) && !channel);
    channel = xQueueCreate(n,bytes);
    REQUIRE(channel);
}
static void spawn(TaskFunction_t fn,u stack,u priority) {
    REQUIRE(stack == 2048 && (priority == 1 || priority == 2));
    TaskHandle_t *slot = priority == 2 ? &consumer : &producer;
    REQUIRE(xTaskCreate(fn,priority==2?"output":"input",stack,nullptr,priority,slot)==pdPASS);
}
static void pause_test(u ms) {
    if(ms==1000) { ++result.polls; return; }
    REQUIRE(ms==100);
    ++result.idle;
    xTaskNotifyGive(supervisor);
    vTaskSuspend(nullptr);
    abort();
}
static u capacity(QueueHandle_t q) {
    REQUIRE(q==channel);
    u n=uxQueueSpacesAvailable(q);
    if(!n) {
        ++result.full;
        // Resume the higher priority receiver. The caller still gets the
        // original full observation and must retry before consuming a byte.
        xTaskNotifyGive(consumer);
    }
    return n;
}
static BaseType_t send_packet(QueueHandle_t q,const void *p,TickType_t wait) {
    REQUIRE(q==channel && !wait);
    const auto *raw=static_cast<const uint8_t *>(p);
    REQUIRE(raw[64]>0 && raw[64]<=63 && raw[raw[64]]==0);
    ++result.sent;
    u count=uxQueueMessagesWaiting(q)+1;
    if(count>result.peak)result.peak=count;
    return xQueueSend(q,p,wait);
}
static BaseType_t receive_packet(QueueHandle_t q,void *p,TickType_t wait) {
    REQUIRE(q==channel && wait==portMAX_DELAY);
    if(saturate && !result.count) REQUIRE(ulTaskNotifyTake(pdTRUE,portMAX_DELAY)==1);
    if(!uxQueueMessagesWaiting(q)) ++result.waits;
    BaseType_t ok=xQueueReceive(q,p,wait);
    REQUIRE(ok==pdPASS && result.count<24);
    Packet &got=result.packets[result.count++];
    auto raw=static_cast<const uint8_t *>(p);
    got.n=raw[64];
    REQUIRE(got.n>0 && got.n<=63 && raw[got.n]==0);
    memcpy(got.data,raw,got.n);
    return ok;
}
static void begin_echo(u n) {
    REQUIRE(result.echoed+1==result.count);
    REQUIRE(n==result.packets[result.echoed].n);
    ++result.echoed;
}
static void emit(u i,u value) {
    auto &msg=result.visible[result.echoed-1];
    REQUIRE(i<63 && i==msg.n && value && value<256);
    msg.data[msg.n++]=value;
}
struct Uart {
    void begin(u baud){ REQUIRE(baud==115200); }
    int available(){
        u n=size-result.consumed;
        return burst && n>burst?burst:n;
    }
    int read(){
        REQUIRE(result.consumed<size);
        return (seed+result.consumed++)&255;
    }
    void println(const char *){ abort(); }
    void printf(const char *,int n){REQUIRE(n==63);}
    void printf(const char *,int n,const char *s){
        begin_echo(n);
        for(int j=0;j<n && s[j];++j)emit(j,uint8_t(s[j]));
    }
} Serial;

static QueueHandle_t measured_create(u n,u bytes){create_channel(n,bytes);return channel;}
static void delay(u n){pause_test(n);}
#undef xQueueCreate
#undef xQueueSend
#undef xQueueReceive
#undef xTaskCreate
#define xQueueCreate measured_create
#define xQueueSend send_packet
#define xQueueReceive receive_packet
#define uxQueueSpacesAvailable capacity
#define xTaskCreate(fn,name,stack,arg,prio,out) spawn(fn,stack,prio)
#include "source.ino"
#undef xQueueCreate
#undef xQueueSend
#undef xQueueReceive
#undef uxQueueSpacesAvailable
#undef xTaskCreate

static void output_task(void *) {
    for(;;)r2r_event(writer,3,0);
}
static void input_task(void *) {
    for(;;)r2r_event(reader,2,0);
}
extern "C" u r2r_device(u op,u a,u b) {
    switch(op) {
    case 1: Serial.begin(a); return 0;
    case 2: pause_test(a); return 0;
    case 822: return Serial.available();
    case 823: return Serial.read();
    case 860: create_channel(a,b); return 1;
    case 861: spawn(b==2?output_task:input_task,a,b); return 0;
    case 862: REQUIRE(a==63); return 0;
    case 863: return capacity(channel);
    case 864: REQUIRE(a<63); tx.data[a]=b; return 0;
    case 865: {
        REQUIRE(a>0 && a<=63);
        tx.data[a]=0; tx.n=a;
        return send_packet(channel,&tx,0)==pdTRUE;
    }
    case 866: receive_packet(channel,&rx,portMAX_DELAY); return rx.n;
    case 867: begin_echo(a); return 0;
    case 868: REQUIRE(a<rx.n);return rx.data[a];
    case 869: emit(a,b);return 0;
    default: abort();
    }
}
static void trial(bool rust) {
    memset(&result,0,sizeof result);
    memset(mainState,0,sizeof mainState);
    memset(writer,0,sizeof writer);
    memset(reader,0,sizeof reader);
    memset(&tx,0,sizeof tx);
    memset(&rx,0,sizeof rx);
    channel=nullptr;
    if(rust) { r2r_event(mainState,0,0); r2r_event(mainState,1,0); }
    else {setup();loop();}
    REQUIRE(ulTaskNotifyTake(pdTRUE,pdMS_TO_TICKS(5000))==1);
    REQUIRE(result.count==result.sent && result.echoed==result.sent);
    REQUIRE(!uxQueueMessagesWaiting(channel) && result.idle==1 && result.polls==1);
    REQUIRE(result.waits>0 && result.peak<=10);
    if(saturate)REQUIRE(result.full==1 && result.peak==10);
    vTaskDelete(producer);vTaskDelete(consumer);
    vQueueDelete(channel);
}
static void dump(const Packet &p) {
    if(!p.n)printf("-");
    static const char hex[]="0123456789abcdef";
    char line[129];
    for(u j=0;j<p.n;++j) {
        line[2*j]=hex[p.data[j]>>4];
        line[2*j+1]=hex[p.data[j]&15];
    }
    line[2*p.n]=0;
    fputs(line,stdout);
}
static void run_test(void *) {
    supervisor=xTaskGetCurrentTaskHandle();
    printf("QUEUE %s\n",R2R_ID);
    u total=0;
    for(u test=0;test<2050;++test) {
        size=test%1024;seed=(size*73+11)&255;burst=test<1024?0:63;
        saturate=test>=2048;
        if(test==2048){size=945;seed=249;burst=63;}
        if(test==2049){size=1100;seed=31;burst=55;}
        trial(false);baseline=result;trial(true);
        REQUIRE(!memcmp(&baseline,&result,sizeof result));
        printf("RUN %lu %lu %lu %lu %lu %lu %lu %lu\n",(unsigned long)size,(unsigned long)seed,
               (unsigned long)burst,(unsigned long)result.consumed,(unsigned long)result.sent,
               (unsigned long)result.peak,(unsigned long)result.full,(unsigned long)result.waits);
        for(u i=0;i<result.count;i++) {
            printf("MSG ");dump(result.packets[i]);printf(" ");dump(result.visible[i]);puts("");
        }
        ++total;
        if (!(total%16)) vTaskDelay(1);
    }
    printf("APP done %lu\n",(unsigned long)total);
    vTaskDelete(nullptr);
}
extern "C" void app_main(void) {
    REQUIRE(xTaskCreatePinnedToCore(run_test,"test",8192,nullptr,3,nullptr,0)==pdPASS);
}
