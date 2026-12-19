#define UPDATE_TRANSFER
#include "web.hpp"
// Volatile test double only. No firmware or device access.
struct SimulatedUpdate {
  bool failed = false;
  bool begin() {
    failed = false;
    return emit(695, 0, 0, 1);
  }
  u write(byte *p, u n) {
    assert(p[0] == 1);
    failed = cycleNo == 11;
    return emit(696, n, 0, failed ? 0 : n);
  }
  bool end(bool b) { return emit(697, b, 0, !failed); }
  bool hasError() { return emit(698, 0, 0, failed); }
  void printError(Console &) { emit(699); }
} Update;
