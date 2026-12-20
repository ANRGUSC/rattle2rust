// One original FreeRTOS task iteration. The ABI yields at the next poll.
// Setup succeeds. Model byte copies, the terminating NUL, and the echoed prefix.
using u = unsigned;
#define NULL nullptr
using uint8_t = unsigned char;
using QueueHandle_t = void *;
constexpr u portMAX_DELAY = 0xffffffff, pdPASS = 1, pdFALSE = 0, pdTRUE = 1, errQUEUE_FULL = 0;
extern "C" u operation(u, u=0, u=0);
extern "C" u attach(u,u,u);
extern "C" void unexpected();
inline QueueHandle_t xQueueCreate(u n,u bytes){return reinterpret_cast<void *>(operation(860,n,bytes));}
inline void xTaskCreate(void (*f)(void *),const char *,u stack,void *,u priority,void *){
    attach(0,reinterpret_cast<u>(f),priority);
    operation(861,stack,priority);
}
inline u uxQueueSpacesAvailable(QueueHandle_t q){
    if(reinterpret_cast<u>(q)!=1)unexpected();
    return operation(863);
}
inline u xQueueSend(QueueHandle_t q,void *ptr,u wait){
    if(reinterpret_cast<u>(q)!=1 || wait!=0)unexpected();
    auto b=static_cast<uint8_t *>(ptr);
    u n=b[64];
    if(n==0 || n>63 || b[n])unexpected();
    for(u i=0;i<n;++i)operation(864,i,b[i]);
    return operation(865,n);
}
inline u xQueueReceive(QueueHandle_t q,void *ptr,u wait){
    if(reinterpret_cast<u>(q)!=1 || wait!=portMAX_DELAY)unexpected();
    u n=operation(866);
    attach(1,reinterpret_cast<u>(ptr),n);
    return 1;
}
inline void delay(u n){operation(2,n);}
struct Console {
    void begin(u rate){operation(1,rate);}
    void println(const char *){unexpected();}
    void printf(const char *,int n){operation(862,n);}
    void printf(const char *,int n,const char *s){
        operation(867,n);
        for(int i=0;i<n;++i){
            uint8_t b=s[i];
            if(operation(868,i)!=b)unexpected();
            if(!b)break;
            operation(869,i,b);
        }
    }
    int available(){return operation(822);}
    int read(){return operation(823);}
} Serial;
#include "source.ino"
