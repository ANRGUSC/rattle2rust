#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
using u = uint32_t;
constexpr u T1 = 1, T2 = 2, T3 = 3;
void op(u n, u a = 0, u b = 0, u r = 0) { printf(" %u %u %u %u", n, a, b, r); }
u sample;
void delay(u t) { op(2, t); }
void (*callbacks[2])();
u attached = 0;
void touchAttachInterrupt(u pin, void (*fn)(), u t) {
  assert(attached < 2);
  callbacks[attached++] = fn;
  op(813, pin, t);
}
void touchInterruptSetThresholdDirection(bool direction) { op(815, direction); }
bool touchInterruptGetLastStatus(u p) {
  bool v = (sample >> (p - 1)) & 1;
  op(814, p, 0, v);
  return v;
}
u touchRead(u p) {
  op(812, p, 0, sample);
  return sample;
}
struct Console {
  void begin(u b) { op(1, b); }
  void println(u n) { op(811, n); }
  void println(const char *s) {
    const char *msgs[] = {"ESP32 Touch Test",
                          "ESP32 Touch Interrupt Test",
                          "Touch 1 detected",
                          "Touch 2 detected",
                          "\n ESP32 Touch Interrupt Test\n",
                          " --- T1 Touched",
                          " --- T1 Released",
                          " --- T2 Touched",
                          " --- T2 Released",
                          "  ---- Touch was Pressed",
                          "  ---- Touch was Released"};
    for (u i = 0; i < 11; ++i)
      if (!strcmp(s, msgs[i])) {
        op(810, i);
        return;
      }
    assert(false);
  }
  void printf(const char *f, u n) {
    assert(!strcmp(f, "T2 pin2 = %d \n"));
    op(816, n);
  }
} Serial;
#include "source.ino"
int main() {
  unsigned event, arg;
  while (scanf("%u%u%u", &event, &arg, &sample) == 3) {
    if (event == 0) {
      attached = 0;
#if KIND == 1
      touchActive = lastTouchActive = false;
      testingLower = true;
#elif KIND >= 2
      touch1detected = touch2detected = false;
#endif
      setup();
    } else if (event == 1)
      loop();
    else {
      assert(arg < attached);
      callbacks[arg]();
    }
#if KIND == 1
    printf(" | %d %d %d\n", touchActive, lastTouchActive, testingLower);
#elif KIND >= 2
    printf(" | %d %d 0\n", touch1detected, touch2detected);
#else
    puts(" | 0 0 0");
#endif
  }
}
