
#include <functional>
enum { FALLING = 2 };
using Action = std::function<void()>;
Action hooks[32];
void attachInterruptArg(u pin, void (*f)(void *), void *p, u edge) {
  emit(600, pin, edge);
  hooks[pin] = [=] { f(p); };
}
void attachInterrupt(u pin, Action f, u edge) {
  emit(601, pin, edge);
  hooks[pin] = f;
}
void detachInterrupt(u pin) {
  emit(602, pin);
  hooks[pin] = {};
}
struct Buttons : Console {
  void printf(const char *f, u n) {
    if (*f == 'S')
      emit(603, n);
    else
      emit(604, f[7] - '0', n);
  }
  void printf(const char *, u pin, u n) { emit(605, pin, n); }
  void println(const char *s) { emit(606, strlen(s)); }
} buttons;
#define Serial buttons
