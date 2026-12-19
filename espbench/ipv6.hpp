#if defined(CASE_WiFiIPv6) || defined(CASE_WiFiBlueToothSwitch)
using WiFiEvent_t = u;
enum {
  WIFI_MODE_APSTA = 3,
  WIFI_OFF = 0,
  WIFI_AP = 2,
  ARDUINO_EVENT_WIFI_AP_START = 0,
  ARDUINO_EVENT_WIFI_AP_STOP,
  ARDUINO_EVENT_WIFI_STA_START,
  ARDUINO_EVENT_WIFI_STA_CONNECTED,
  ARDUINO_EVENT_WIFI_STA_GOT_IP6,
  ARDUINO_EVENT_WIFI_STA_GOT_IP,
  ARDUINO_EVENT_WIFI_STA_DISCONNECTED,
  ARDUINO_EVENT_WIFI_STA_STOP,
  ARDUINO_EVENT_WIFI_AP_GOT_IP6
};
struct Dual : WifiStub {
  void softAPsetHostname(const char *) { emit(318); }
  void setHostname(const char *) { emit(319); }
  void softAPenableIPv6() { emit(320); }
  void softAP(const char *) { emit(321); }
  void enableIPv6() { emit(322); }
  u linkLocalIPv6() { return emit(323, 0, 0, 21 + seed); }
  u softAPlinkLocalIPv6() { return emit(324, 0, 0, 41 + seed); }
  void hostByName(const char *s, IPAddress &a) {
    assert(!strcmp(s, "time.nist.gov"));
    a.v = emit(325, 0, 0, 0xc0000201 + seed);
  }
} dual;
#define WiFi dual
void btStart() { emit(326); }
void btStop() { emit(327); }
struct {
  u getSdkVersion() { return emit(248, 0, 0, 321); }
} info;
#define ESP info
struct RadioConsole : Console {
  u left;
  u available() { return emit(253, 0, 0, left); }
  u read() {
    assert(left);
    return emit(254, 0, 0, seed + --left);
  }
  void println(u v) { emit(8, v); }
  void println(const char *s) {
    const char *labels[] = {"** Starting BT",
                            "** Stopping BT",
                            "** Starting STA",
                            "** Stopping STA",
                            "** Starting AP",
                            "** Stopping WiFi",
                            "** Starting STA+BT",
                            "** Stopping WiFi+BT",
                            "AP Started",
                            "AP Stopped",
                            "STA Started",
                            "STA Connected",
                            "STA Disconnected",
                            "STA Stopped",
                            "Press the button to select the next mode"};
    for (u i = 0; i < 15; i++)
      if (!strcmp(s, labels[i])) {
        emit(328, i);
        return;
      }
    abort();
  }
  void print(const char *s) { emit(329, s[0], s[7]); }
  void printf(const char *, u h, u m, u sec) { emit(330, h, m * 60 + sec); }
} radioConsole;
#define Serial radioConsole
struct NetworkUDP {
  void begin(u port) { emit(331, port); }
  void beginPacket(IPAddress a, u port) { emit(332, a.v, port); }
  void write(byte *p, u n) {
    for (u j = 0; j < n; j++)
      emit(333, j, p[j]);
  }
  void endPacket() { emit(334); }
  u parsePacket() {
    u sizes[] = {0, 12, 48, 64, 48};
    return emit(335, 0, 0, sizes[seed]);
  }
  void read(byte *p, u n) {
    assert(n == 48);
    u stamp = seed == 4 ? 1 : 3900000000u + seed * 50123 + cycleNo;
    for (u j = 0; j < n; j++)
      p[j] = emit(336, j, 0,
                  j >= 40 && j <= 43 ? (stamp >> (8 * (43 - j))) & 255 : 0);
  }
  void clear() { emit(337); }
};
#endif
