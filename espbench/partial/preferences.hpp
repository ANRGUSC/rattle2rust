struct ScheduleStorage {
  byte data[12];
  u length;
  void begin(const char *s) {
    assert(!strcmp(s, "schedule"));
    emit(514);
  }
  void putBytes(const char *, const void *p, size_t n) {
    assert(n <= sizeof(data));
    length = n;
    memcpy(data, p, n);
    emit(515, n);
    for (u i = 0; i < n; i++)
      emit(516, i, data[i]);
  }
  u getBytesLength(const char *) {
#ifdef REPAIRED
    return emit(517, 0, 0, length);
#else
    // The only path executed with the original source returns before the
    // append.
    assert(length == 8);
    return emit(517, 0, 0, 7);
#endif
  }
  void getBytes(const char *, char *p, u n) {
    assert(n <= length);
    for (u i = 0; i < n; i++)
      p[i] = emit(518, i, 0, data[i]);
  }
};
#define Preferences ScheduleStorage
void log_e(const char *) { emit(519); }
struct PrefConsole : Console {
  void printf(const char *, byte x) { emit(520, x); }
  void printf(const char *, u h, u m, u a, u b) {
    emit(521, h, m);
    emit(522, a, b);
  }
} prefLog;
#define Serial prefLog
