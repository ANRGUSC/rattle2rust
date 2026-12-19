enum { SERIAL_8N1 = 1, UART_MODE_RS485_HALF_DUPLEX = 2 };
struct EchoBus {
  u polls;
  void begin(u baud, u cfg, u rx, u tx) {
    assert(cfg == 1 && rx == 16);
    polls = 0;
    emit(628, baud, tx);
  }
  operator bool() { return emit(629, 0, 0, polls++ >= seed); }
  bool setPins(int a, int b, int c, u pin) {
    assert(a == -1 && b == -1 && c == -1);
    return emit(630, pin, 0, seed != 1);
  }
  bool setMode(u mode) { return emit(631, mode, 0, seed != 2); }
  u available() { return emit(632, 0, 0, cycleNo % 2); }
  u read() { return emit(633, 0, 0, cycleNo * 5); }
  void write(u b) { emit(634, b); }
} Serial1;
struct Local : Console {
  void print(const char *s) { emit(635, strstr(s, "pins") != nullptr); }
  u available() { return emit(636, 0, 0, cycleNo % 3); }
  u read() { return emit(637, 0, 0, cycleNo * 9); }
} uart;
#define Serial uart
