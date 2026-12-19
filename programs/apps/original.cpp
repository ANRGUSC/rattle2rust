#include <cassert>
#include <cstdio>
#include <cstring>
#include <string>
using u = unsigned;
using byte = unsigned char;
using String = std::string;
#define ARDUINO_USB_MODE 0
#define CONFIG_BT_ENABLED 1
#define CONFIG_BLUEDROID_ENABLED 1
#define CONFIG_BT_SPP_ENABLED 1
enum {
  HIGH = 1,
  LOW = 0,
  INPUT_PULLUP = 2,
  SS = 4,
  WIFI_STA = 1,
  WL_CONNECTED = 3,
  CONSUMER_CONTROL_VOLUME_INCREMENT = 233
};
static u mode, datum, tries, left;
u op(u n, u a = 0, u b = 0, u r = 0) {
  printf(" %u %u %u %u", n, a, b, r);
  return r;
}
void delay(u n) { op(2, n); }
void pinMode(u p, u m) { op(841, p, m); }
void digitalWrite(u p, u v) {
  assert(p == SS);
  op(832, v);
}
int digitalRead(u p) { return op(844, p, 0, mode & 1); }
struct Role {
  u id;
};
struct SerialPort {
  u id;
  void begin(u b) { op(1, b); }
  int available() { return op(822, id, 0, (mode >> id) & 1); }
  int read() { return op(823, id, 0, datum ^ (id * 255)); }
  void write(byte b) { op(824, id, b); }
  void println(u v) { op(831, v); }
  void println(Role v) { op(851, v.id); }
  void print(const char *s) {
    if (!strcmp(s, "."))
      op(837, 0);
    else {
      assert(!strcmp(s, "Thread Node State: "));
      op(837, 4);
    }
  }
  void println(const char *s) {
    if (!strcmp(s, ""))
      op(837, 1);
    else if (!strcmp(s, "WiFi connected"))
      op(837, 2);
    else if (!strcmp(s, "========================================="))
      op(837, 3);
    else {
      assert(!strcmp(
          s, "OpenThread CLI started - type 'help' for a list of commands."));
      op(837, 5);
    }
  }
  void printf(const char *fmt, const char *s) {
    if (!strcmp(s, "node")) {
      assert(!strcmp(fmt, "ESP Insights enabled Node ID %s\n"));
      op(840, 1);
    } else {
      assert(!strcmp(s, "ESP32-BT-Slave"));
      op(854);
    }
  }
} Serial{0};
struct BluetoothSerial : SerialPort {
  BluetoothSerial() : SerialPort{1} {}
  void begin(String s) {
    assert(s == "ESP32-BT-Slave");
    op(853);
  }
};
struct WireBus {
  void begin() { op(820); }
  void beginTransmission(u a) { op(825, a); }
  void write(u v) { op(826, v); }
  void endTransmission() { op(827); }
  void requestFrom(u a, u n) {
    op(828, a, n);
    left = (mode >> 1) & 1;
  }
  u available() { return op(829, 0, 0, left); }
  u read() {
    assert(left);
    left--;
    return op(830, 0, 0, datum);
  }
} Wire;
struct SpiBus {
  void begin() { op(821); }
  byte transfer(byte b) { return op(833, b, 0, (datum + b) & 255); }
} SPI;
struct Wifi {
  void mode(u m) { op(834, m); }
  void begin(const char *, const char *) { op(835); }
  u status() { return op(836, 0, 0, tries++ < (::mode >> 1) ? 0 : 3); }
} WiFi;
struct Monitor {
  bool begin(const char *) { return op(838, 0, 0, mode & 1); }
  const char *nodeID() {
    op(839, 0, 0, 1);
    return "node";
  }
} Insights;
struct USBHIDConsumerControl {
  void begin() { op(842); }
  void press(u key) { op(845, key); }
  void release() { op(846); }
};
struct Device {
  void begin() { op(843); }
} USB;
struct Thread {
  void begin(bool start = true) { op(847, start); }
  void otPrintNetworkInformation(SerialPort &) { op(849); }
  Role otGetStringDeviceRole() { return {op(850, 0, 0, mode % 5)}; }
} OThread;
struct Cli {
  void begin() { op(848); }
  void startConsole(SerialPort &) { op(852); }
} OThreadCLI;
#include "source.ino"
int main() {
  unsigned event;
  while (scanf("%u%u%u", &event, &mode, &datum) == 3) {
    if (!event) {
#if BUTTON
      previousButtonState = HIGH;
#endif
      tries = 0;
      setup();
    } else
      loop();
#if BUTTON
    printf(" | %d\n", previousButtonState);
#else
    puts(" | 0");
#endif
  }
}
