#define SOC_LEDC_TIMER_BIT_WIDTH 14
void ledcAttach(u pin, u rate, u bits) {
  assert(bits == 8);
  emit(621, pin, rate);
}
bool ledcChangeFrequency(u pin, u rate, u bits) {
  assert(pin == 2);
  return emit(622, rate, bits, rate >= 1 + seed && rate <= (80000000u >> bits));
}
void report(const char *) { emit(623); }
void report(const char *, const char *, u r, const char *, u a, const char *,
            u b) {
  emit(624, r, a);
  emit(625, r, b);
}
#define printf report
void ledcDetach(u pin) { emit(626, pin); }
