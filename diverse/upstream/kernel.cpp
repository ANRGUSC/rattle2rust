namespace {
// Single-core snapshot. No intervening changes to observed fields.
using uint32_t=unsigned;
using BaseType_t=int;
using UBaseType_t=unsigned;
using TickType_t=unsigned;
struct TCB_t{unsigned uxPriority,uxBasePriority,uxMutexesHeld,xEventListItem;};
using TaskHandle_t=TCB_t*;
struct TimeOut_t{unsigned xTimeOnEntering,xOverflowCount;};
static TCB_t current;
static TCB_t *const pxCurrentTCB=&current;
static unsigned xTickCount,uxSchedulerSuspended,xNumOfOverflows,xSchedulerRunning;
static unsigned xNextTaskUnblockTime,uxTopReadyPriority=0,peers,count,head;
#define configNUMBER_OF_CORES 1
#define configMAX_PRIORITIES 32
#define tskIDLE_PRIORITY 0
#define pdFALSE 0
#define pdTRUE 1
#define taskSCHEDULER_SUSPENDED 0
#define taskSCHEDULER_NOT_STARTED 1
#define taskSCHEDULER_RUNNING 2
#define portMAX_DELAY (~0u)
#define taskEVENT_LIST_ITEM_VALUE_IN_USE (1u<<31)
#define NULL nullptr
#define listCURRENT_LIST_LENGTH(p) peers
#define listLIST_IS_EMPTY(p) (!count)
#define listGET_ITEM_VALUE_OF_HEAD_ENTRY(p) head
#define listGET_LIST_ITEM_VALUE(p) (*(p))
#define listSET_LIST_ITEM_VALUE(p,v) (*(p)=(v))
#define listIS_CONTAINED_WITHIN(a,b) 0
#define uxListRemove(p) 1
#define xTaskResumeAll() 1
#define configASSERT(...) ((void)0)
#define mtCOVERAGE_TEST_MARKER(...) ((void)0)
#define portRESET_READY_PRIORITY(...) ((void)0)
#define prvAddCurrentTaskToDelayedList(...) ((void)0)
#define prvAddTaskToReadyList(...) ((void)0)
#define taskENTER_CRITICAL(...) ((void)0)
#define taskEXIT_CRITICAL(...) ((void)0)
#define taskTASK_IS_RUNNING(...) ((void)0)
#define taskYIELD_WITHIN_API(...) ((void)0)
#define traceENTER_uxTaskResetEventItemValue(...) ((void)0)
#define traceENTER_xTaskCheckForTimeOut(...) ((void)0)
#define traceENTER_xTaskDelayUntil(...) ((void)0)
#define traceENTER_xTaskGetSchedulerState(...) ((void)0)
#define traceENTER_xTaskPriorityDisinherit(...) ((void)0)
#define traceENTER_xTaskPriorityInherit(...) ((void)0)
#define traceRETURN_uxTaskResetEventItemValue(...) ((void)0)
#define traceRETURN_xTaskCheckForTimeOut(...) ((void)0)
#define traceRETURN_xTaskDelayUntil(...) ((void)0)
#define traceRETURN_xTaskGetSchedulerState(...) ((void)0)
#define traceRETURN_xTaskPriorityDisinherit(...) ((void)0)
#define traceRETURN_xTaskPriorityInherit(...) ((void)0)
#define traceTASK_DELAY_UNTIL(...) ((void)0)
#define traceTASK_PRIORITY_DISINHERIT(...) ((void)0)
#define traceTASK_PRIORITY_INHERIT(...) ((void)0)
#define vTaskInternalSetTimeOutState(...) ((void)0)
#define vTaskSuspendAll(...) ((void)0)
@delay@
@idle@
@timeout@
@state@
@inherit@
@disinherit@
@unblock@
@event@
static bool boot,isr,idle_thread;
#define k_is_pre_kernel() boot
#define k_is_in_isr() isr
#define z_is_idle_thread_object(t) idle_thread
#define arch_irq_unlocked(k) ((k)!=0)
#define arch_is_in_isr() isr
@yield_ok@
@resched@
}
#define F(id) extern "C" unsigned ref_##id(unsigned x,unsigned y,unsigned z)
F(delay){xTickCount=z;return xTaskDelayUntil(&x,y);}
F(idle){current.uxPriority=x;peers=y;xNextTaskUnblockTime=z;xTickCount=0;return prvGetExpectedIdleTime();}
F(timeout){TimeOut_t t{x,0};xTickCount=y;xNumOfOverflows=z>>31;unsigned wait=z&0x7fffffff;return xTaskCheckForTimeOut(&t,&wait);}
F(state){xSchedulerRunning=x;uxSchedulerSuspended=y;auto r=xTaskGetSchedulerState();return r==taskSCHEDULER_RUNNING?2:r==taskSCHEDULER_SUSPENDED?1:0;}
F(inherit){TCB_t holder{x&31,x&31,1,0};current.uxPriority=y&31;xTaskPriorityInherit(&holder);return holder.uxPriority;}
F(disinherit){current={x&31,y&31,z,0};xTaskPriorityDisinherit(&current);return current.uxPriority;}
F(unblock){count=x;head=y;prvResetNextTaskUnblockTime();return xNextTaskUnblockTime;}
F(event){current.uxPriority=x&31;uxTaskResetEventItemValue();return current.xEventListItem;}
F(yield_ok){boot=x;isr=y;idle_thread=z;return k_can_yield();}
F(resched){isr=y;return resched(x);}
