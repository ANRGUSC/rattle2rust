#include <ctime>
#include <sys/time.h>
void (*adjust)(timeval *);
void esp_sntp_servermode_dhcp(u n) { emit(646, n); }
void sntp_set_time_sync_notification_cb(decltype(adjust) cb) {
  adjust = cb;
  emit(647);
}
void configTime(u g, u d, const char *, const char *) { emit(648, g, d); }
bool getLocalTime(tm *t) {
  t->tm_sec = emit(649, 0, 0, cycleNo * 5);
  return emit(650, 0, 0, cycleNo > 0);
}
struct ClockLog : Console {
  void printf(const char *, const char *) { emit(651); }
  void print(const char *s) { emit(652, *s); }
  void println(const char *s) { emit(653, *s); }
  void println(tm *t, const char *) { emit(654, t->tm_sec); }
} logClock;
#define Serial logClock
