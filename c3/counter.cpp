#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using u = uint32_t;
static u stored;
static bool present, opened, restarted;
static std::vector<u> logValues;
struct Preferences {
  bool begin(const char *name, bool ro) {
    assert(!opened && !ro && !strcmp(name, "my-app"));
    return opened = true;
  }
  u getUInt(const char *key, u initial) {
    assert(opened && !strcmp(key, "counter") && initial == 0);
    return present ? stored : initial;
  }
  u putUInt(const char *key, u v) {
    assert(opened && !strcmp(key, "counter"));
    stored = v;
    present = true;
    return 4;
  }
  void end() {
    assert(opened);
    opened = false;
  }
};
struct Console {
  void begin(u speed) { assert(speed == 115200); }
  void println(const char * = nullptr) {}
  void printf(const char *, u v) { logValues.push_back(v); }
} Serial;
void delay(u ms) { assert(ms == 10000 && !opened); }
struct Platform {
  void restart() {
    assert(!opened && !restarted);
    restarted = true;
  }
} ESP;
#include "source.ino"
extern "C" void dispatch(u *, u, u);
extern "C" u io(u op, u a, u b) {
  switch (op) {
  case 1:
    Serial.begin(a);
    break;
  case 7:
  case 9:
    break;
  case 19:
    preferences.begin("my-app", false);
    break;
  case 20:
    return preferences.getUInt("counter", 0);
  case 3:
    assert(a == 7);
    logValues.push_back(b);
    break;
  case 21:
    preferences.putUInt("counter", a);
    break;
  case 22:
    preferences.end();
    break;
  case 2:
    delay(a);
    break;
  case 23:
    ESP.restart();
    break;
  default:
    assert(false);
  }
  return 0;
}
int main() {
  for (bool port : {false, true}) {
    for (bool seeded : {false, true}) {
      stored = UINT32_MAX - 1;
      present = seeded;
      u expected = present ? stored : 0;
      for (u i = 0; i < 10000; i++) {
        u state[128] = {};
        logValues.clear();
        restarted = false;
        if (port)
          dispatch(state, 0, 0);
        else
          setup();
        ++expected;
        assert(!opened && restarted && present && stored == expected &&
               logValues.size() == 1 && logValues.front() == expected);
      }
    }
  }
  puts("StartCounter 20000 boots per implementation including wraparound "
       "passed");
}
