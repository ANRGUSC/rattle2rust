#if defined(CASE_EddystoneURL_Beacon) || defined(CASE_EddystoneTLM_Beacon) ||  \
    defined(CASE_iBeacon)
#include <cmath>
#include <sys/time.h>
#define RTC_DATA_ATTR
enum { ESP_PWR_LVL_N12 = 1 };
struct BLEUUID {
  u id = 0;
  BLEUUID(uint16_t i) : id(i) {}
  BLEUUID(const char *s) { assert(strlen(s) == 36); }
  operator const char *() const {
    return "7A0247E7-8E88-409B-A959-AB5092DDB03E";
  }
};
struct BLEBeacon {
  void setManufacturerId(u n) { emit(338, n); }
  void setMajor(u n) { emit(339, n); }
  void setMinor(u n) { emit(340, n); }
  void setSignalPower(u n) { emit(341, n); }
  void setProximityUUID(BLEUUID) { emit(342); }
  String getData() { return "beacon"; }
};
struct BLEAdvertisementData {
  void setFlags(u f) { emit(343, f); }
  void setManufacturerData(String s) {
    assert(s == "beacon");
    emit(344);
  }
  void addData(String s) { emit(345, std::stoul(s)); }
  void setName(const char *n) { emit(346, !strcmp(n, "ESP32 URLBeacon")); }
  void setServiceData(BLEUUID id, String s) { emit(347, id.id, std::stoul(s)); }
};
u urlIndex(const char *s) {
  const char *urls[] = {"http://www.espressif.com/",
                        "https://www.texas.gov",
                        "http://en.mapy.cz",
                        "https://arduino.cc",
                        "google.com",
                        "diginfo.tv"};
  for (u i = 0; i < 6; i++)
    if (!strcmp(s, urls[i]))
      return i;
  abort();
}
struct BLEEddystoneURL {
  u i;
  void setPower(u p) { emit(348, p); }
  bool setSmartURL(String s) {
    i = urlIndex(s.c_str());
    return emit(349, i, 0, cycleNo != 2);
  }
  String getFrame() { return std::to_string(i); }
};
struct BLEEddystoneTLM {
  u voltage;
  float temp;
  void setVolt(u v) {
    emit(350, v);
    voltage = v;
  }
  void setTemp(float t) {
    emit(351, std::lround(t * 100));
    temp = t;
  }
  u getVolt() { return voltage; }
  float getTemp() { return temp; }
  uint16_t getRawTemp() { return emit(352, 0, 0, uint16_t(int(temp * 256))); }
  String getData() { return std::to_string(voltage); }
};
int random(int a, int b) {
  return int(emit(353, a, b, a + (b - a) * cycleNo / 5));
}
int clockNow(timeval *t, void *) {
  t->tv_sec = emit(354, 0, 0, 100 + cycleNo * 20);
  return 0;
}
#define gettimeofday clockNow
void esp_deep_sleep(u t) { emit(355, t); }
struct BeaconConsole : Console {
  using Console::println;
  void println(const char *s) {
    const char *labels[] = {"Initializing...",
                            "iBeacon + service defined and advertising!",
                            "deviceConnected = true",
                            "deviceConnected = false",
                            "iBeacon advertising restarted",
                            "Smart URL set ERR",
                            "Advertising started...",
                            "Enter deep sleep",
                            "Advertising started for 10s ..."};
    for (u i = 0; i < 9; i++)
      if (!strcmp(s, labels[i])) {
        emit(356, i);
        return;
      }
    Console::println(s);
  }
  void printf(const char *) { emit(357); }
  void printf(const char *, u v) { emit(358, v); }
  void printf(const char *, int v) { emit(358, v); }
  void printf(const char *, float t) { emit(359, std::lround(t * 100)); }
  void printf(const char *, long a, long b) { emit(360, a, b); }
  void printf(const char *, u a, u b) { emit(361, a, b); }
  void printf(const char *, const char *url) { emit(362, urlIndex(url)); }
} beaconConsole;
#define Serial beaconConsole
#endif
