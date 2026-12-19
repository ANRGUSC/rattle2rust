#include "fade.hpp"
void (*done)();
void ledcFade(u p, u a, u b, u ms) {
  assert(p == 4 && ms == 3000);
  emit(616, a, b);
}
void ledcFadeWithInterrupt(u p, u a, u b, u ms, void (*f)()) {
  assert(p == 4 && ms == 3000);
  done = f;
  emit(617, a, b);
}
struct FadeLog : Console {
  void println(const char *s) {
    const char *l[] = {"LED Fade on started.", "LED Fade off started.",
                       "LED fade ended", "LED Fade in started.",
                       "LED Fade out started."};
    for (u j = 0; j < 5; j++)
      if (!strcmp(l[j], s)) {
        emit(618, j);
        return;
      }
    abort();
  }
} fadeLog;
#define Serial fadeLog
