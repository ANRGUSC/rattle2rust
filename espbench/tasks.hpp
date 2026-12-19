#if defined(CASE_Semaphore) || defined(CASE_Mutex)
#include <ucontext.h>
constexpr u portMAX_DELAY = ~0u, portTICK_PERIOD_MS = 1, tskIDLE_PRIORITY = 0,
            pdTRUE = 1;
struct Token {
  u count, limit;
};
using SemaphoreHandle_t = Token *;
Token tok;
struct Worker {
  ucontext_t ctx;
  char stack[65536];
  void (*f)(void *);
  void *arg;
};
static Worker workers[8];
static u current_worker, task_count;
static ucontext_t dispatcher;
static void yield_to_scheduler() {
  if (swapcontext(&workers[current_worker].ctx, &dispatcher))
    abort();
}
static void start_worker() {
  auto &w = workers[current_worker];
  w.f(w.arg);
  abort();
}
static void resume_worker(u id) {
  current_worker = id;
  emit(0, 2, id);
  if (swapcontext(&dispatcher, &workers[id].ctx))
    abort();
}
void xTaskCreate(void (*f)(void *), const char *, u stack, void *arg, u prio,
                 void *) {
  auto &w = workers[task_count];
  w.f = f;
  w.arg = arg;
  if (getcontext(&w.ctx))
    abort();
  w.ctx.uc_link = &dispatcher;
  w.ctx.uc_stack.ss_sp = w.stack;
  w.ctx.uc_stack.ss_size = sizeof(w.stack);
  w.ctx.uc_stack.ss_flags = 0;
  makecontext(&w.ctx, start_worker, 0);
  assert(stack == 2048);
  emit(159, task_count++, prio);
}
void vTaskDelay(u n) {
  emit(160, n);
  yield_to_scheduler();
}
void delay(u n) {
  emit(2, n);
  yield_to_scheduler();
}
Token *xSemaphoreCreateCounting(u limit, u count) {
  tok = {count, limit};
  emit(161, limit, count);
  return &tok;
}
Token *xSemaphoreCreateMutex() { return xSemaphoreCreateCounting(1, 1); }
bool xSemaphoreGive(Token *t) {
  bool ok = t->count < t->limit;
  if (ok)
    t->count++;
  return emit(162, 0, 0, ok);
}
u xSemaphoreTake(Token *t, u wait) {
  assert(wait == portMAX_DELAY);
#ifdef CASE_Semaphore
  static bool started[8];
  if (started[current_worker])
    yield_to_scheduler();
  started[current_worker] = true;
#endif
  while (!t->count) {
    emit(163, wait, 0, 0);
    yield_to_scheduler();
  }
  t->count--;
  return emit(163, wait, 0, 1);
}
#else
void delay(u n) { emit(2, n); }
#endif
