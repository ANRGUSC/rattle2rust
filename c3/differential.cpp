#include "ring.h"
#include <array>
#include <cassert>
#include <cstdio>
#include <deque>
#include <random>
#include <utility>
#include <vector>
using u = uint32_t;
using Log = std::vector<std::pair<u, u>>;
static Log sketchOut, portOut;
static void (*hooks[2])(void *);
static void *contexts[2];
static bool inject = false;
enum { INPUT_PULLUP = 2, FALLING = 2 };
static void pinMode(u pin, u mode) {
  assert((pin == 16 || pin == 17) && mode == INPUT_PULLUP);
}
static void attachInterruptArg(u pin, void (*fn)(void *), void *arg, u edge) {
  assert((pin == 16 || pin == 17) && edge == FALLING);
  hooks[pin - 16] = fn;
  contexts[pin - 16] = arg;
}
struct SerialLog {
  void begin(u n) { assert(n == 115200); }
  void printf(const char *, u pin, u n) {
    sketchOut.emplace_back(pin, n);
    if (inject) {
      inject = false;
      hooks[0](contexts[0]);
    }
  }
} Serial;
#include "source.ino"

extern "C" void dispatch(u *, u, u);
extern "C" u io(u op, u a, u b) {
  switch (op) {
  case 1:
    Serial.begin(a);
    break;
  case 36:
    pinMode(a, b);
    break;
  case 600:
    assert((a == 16 || a == 17) && b == 2);
    break;
  case 605:
    portOut.emplace_back(a, b);
    break;
  default:
    std::abort();
  }
  return 0;
}
struct Trial {
  Ring<32> q;
  std::deque<InterruptEvent> oracle;
  std::array<u, 128> s{};
  u rejected = 0, delivered = 0, offered = 0;
  Trial(u init = 0) {
    button1 = {16, init, 0};
    button2 = {17, init, 0};
    setup();
    dispatch(s.data(), 0, 0);
    s[0] = s[1] = init;
  }
  void verify() {
    assert(s[0] == button1.numberKeyPresses &&
           s[1] == button2.numberKeyPresses);
    assert(s[2] == u(button1.pressed) && s[3] == u(button2.pressed));
    assert(sketchOut == portOut);
    assert(q.used == oracle.size() && q.dropped == rejected);
    assert(offered == rejected + delivered + q.used);
    for (u i = 0; i < q.used; i++) {
      auto x = q.slots[(q.head + i) % 32];
      assert(x.arg == oracle[i].arg && x.ms == oracle[i].ms);
    }
  }
  void edge(u b) {
    InterruptEvent e{b, offered++};
    bool accepted = q.push(e);
    assert(accepted == (oracle.size() < 32));
    if (accepted)
      oracle.push_back(e);
    else
      ++rejected;
    verify();
  }
  void take() {
    InterruptEvent item{};
    bool got = q.pop(item);
    assert(got == !oracle.empty());
    if (got) {
      auto x = oracle.front();
      oracle.pop_front();
      assert(item.arg == x.arg && item.ms == x.ms);
      hooks[x.arg](contexts[x.arg]);
      dispatch(s.data(), 2, item.arg);
      ++delivered;
    }
    verify();
  }
  void poll() {
    loop();
    dispatch(s.data(), 1, 0);
    verify();
    sketchOut.clear();
    portOut.clear();
  }
  void batch(u count) {
    for (u i = 0; i < count; i++)
      edge(i % 2);
    while (q.used)
      take();
    poll();
  }
};
int main() {
  // Interrupt after the first report and before the original flag clear.
  setup();
  hooks[0](contexts[0]);
  inject = true;
  loop();
  loop();
  assert(button1.numberKeyPresses == 2 && !button1.pressed &&
         sketchOut.size() == 1 && sketchOut[0] == std::make_pair(16u, 1u));
  sketchOut.clear();
  puts("Split poll reproduced: two presses, only the first reported.");
  Trial t;
  t.batch(5);
  assert(t.s[0] == 3 && t.s[1] == 2);
  t.batch(40);
  t.batch(0);
  assert(t.delivered == 37 && t.rejected == 8 && t.s[0] == 19 && t.s[1] == 18);
  Ring<1> tiny;
  tiny.dropped = UINT32_MAX;
  assert(tiny.push({0, 0}) && !tiny.push({1, 0}) && tiny.dropped == 0);
  for (u word = 0; word < (1u << 16); word++) {
    Trial x(UINT32_MAX - 1);
    for (u j = 0; j < 16; j += 2) {
      u a = (word >> j) & 3;
      if (a < 2)
        x.edge(a);
      else if (a == 2)
        x.take();
      else
        x.poll();
    }
  }
  std::mt19937 rng(20261219);
  Trial x(UINT32_MAX - 3);
  for (u i = 0; i < 1000000; i++) {
    u a = rng() % 9;
    if (a < 5)
      x.edge(rng() % 2);
    else if (a < 8)
      x.take();
    else
      x.poll();
  }
  x.batch(0);
  printf("65536 schedules, 1000000 stress actions, delivered %u, rejected %u\n",
         x.delivered, x.rejected);
}
