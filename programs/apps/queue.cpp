#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
using u = unsigned;
using QueueHandle_t = void *;
constexpr u portMAX_DELAY = 0xffffffff, pdPASS = 1, pdFALSE = 0, pdTRUE = 1,
            errQUEUE_FULL = 0;
static void op(u n, u a = 0, u b = 0, u r = 0) {
  printf(" %u %u %u %u", n, a, b, r);
}
struct Yield {};
static std::deque<std::array<uint8_t, 65>> fifo;
static std::deque<uint8_t> uart;
static bool active;
static void enter() {
  if (active)
    throw Yield{};
  active = true;
}
QueueHandle_t xQueueCreate(u n, u bytes) {
  assert(n == 10 && bytes == 65);
  op(860, n, bytes, 1);
  return &fifo;
}
void xTaskCreate(void (*)(void *), const char *, u stack, void *, u priority,
                 void *) {
  op(861, stack, priority);
}
u uxQueueSpacesAvailable(QueueHandle_t) {
  u n = 10 - fifo.size();
  op(863, 0, 0, n);
  return n;
}
u xQueueSend(QueueHandle_t, void *data, u wait) {
  assert(wait == 0 && fifo.size() < 10);
  auto p = static_cast<uint8_t *>(data);
  u n = p[64];
  assert(n > 0 && n <= 63 && !p[n]);
  std::array<uint8_t, 65> msg{};
  msg[64] = n;
  for (u i = 0; i < n; ++i) {
    msg[i] = p[i];
    op(864, i, p[i]);
  }
  fifo.push_back(msg);
  op(865, n, 0, 1);
  return 1;
}
u xQueueReceive(QueueHandle_t, void *data, u wait) {
  enter();
  assert(wait == portMAX_DELAY);
  if (fifo.empty()) {
    op(866);
    throw Yield{};
  }
  auto msg = fifo.front();
  fifo.pop_front();
  memcpy(data, msg.data(), 65);
  op(866, 0, 0, msg[64]);
  return pdPASS;
}
void delay(u t) { op(2, t); }
struct Port {
  void begin(u n) { op(1, n); }
  void println(const char *) { assert(false); }
  void printf(const char *, int n) { op(862, n); }
  void printf(const char *, int n, const char *bytes) {
    op(867, n);
    for (int i = 0; i < n; i++) {
      u v = uint8_t(bytes[i]);
      op(868, i, 0, v);
      if (!v)
        break;
      op(869, i, v);
    }
  }
  int available() {
    enter();
    op(822, 0, 0, uart.size());
    return uart.size();
  }
  int read() {
    assert(!uart.empty());
    u b = uart.front();
    uart.pop_front();
    op(823, 0, 0, b);
    return b;
  }
} Serial;
#include "source.ino"
int main() {
  u event, n, seed;
  while (scanf("%u%u%u", &event, &n, &seed) == 3) {
    if (event == 0) {
      uart.clear();
      fifo.clear();
    }
    for (u i = 0; i < n; i++)
      uart.push_back((seed + i) & 255);
    active = false;
    try {
      if (!event)
        setup();
      else if (event == 1)
        loop();
      else if (event == 2)
        TaskReadFromSerial(nullptr);
      else
        TaskWriteToSerial(nullptr);
    } catch (Yield) {
    }
    puts(" | 0");
  }
}
