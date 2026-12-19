struct Demo : Console {
  void print(const char *) { emit(608); }
  u baudRate() { return emit(609, 0, 0, seed * 9600); }
  void end() { emit(610); }
} demo;
#define Serial demo
void log_e(const char *) { emit(611); }
