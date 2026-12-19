#define FILE_TRANSFER
#include "web.hpp"
struct File {
  bool opened = false;
  operator bool() { return opened; }
  void write(byte *p, u n) {
    assert(n == 8 && p[0] == 1);
    emit(688, n);
  }
  void close() {
    emit(689);
    opened = false;
  }
};
struct {
  u tries = 0;
  bool begin() { return emit(690, 0, 0, tries++ > 0); }
  bool exists(char *p) { return emit(691, std::stoul(p + 1), 0, cycleNo == 0); }
  void remove(char *p) { emit(692, std::stoul(p + 1)); }
  File open(const char *p, u mode) {
    return {bool(emit(693, std::stoul(p + 1), mode, cycleNo == 0))};
  }
} SD;
