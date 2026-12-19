#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
using byte = uint8_t;
using u = uint32_t;
static u seed, cycleNo;
static u emit(u op, u a = 0, u b = 0, u value = 0) {
  u fields[] = {op, a, b, value};
  assert(fwrite(fields, 4, 4, stdout) == 4);
  return value;
}
#include "tasks.hpp"
struct Console {
  void flush() { emit(217); }
  void println(const std::string &s) {
    if (s == "Connecting to WiFi network: your-ssid") {
      emit(232);
      return;
    }
    emit(218, std::stoul(s));
  }

  template <class... Args> void printf_replay(Args... args) { printf(args...); }
#ifdef CASE_Mutex
  void printf(const char *header) {
    assert(!strcmp(header, " Task 0          | Task 1\n"));
    emit(164);
  }
  void printf(const char *format, char *line) {
    printf(format, (const char *)line);
  }
#endif
  void begin(u baud) { emit(1, baud); }
  void setDebugOutput(bool flag) { emit(4, flag); }
  void printf(const char *format, u a) {
    if (!strcmp(format, "[SETUP] WAIT %d...\n")) {
      emit(219, a);
      return;
    }
    if (!strcmp(format, "[HTTP] GET... code: %d\n")) {
      emit(220, a);
      return;
    }
#if defined(CASE_TWAItransmit) || defined(CASE_TWAIreceive)
    const char *can[] = {
        "Bus error count: %lu\n", "TX buffered: %lu\t", "TX error: %lu\t",
        "TX failed: %lu\n",       "ID: %lx\nByte:",     " %d = %02x,",
        "RX buffered: %lu\t",     "RX missed: %lu\t",   "RX overrun %lu\n"};
    for (u i = 0; i < sizeof can / sizeof *can; i++)
      if (!strcmp(format, can[i])) {
        emit(191, i, a);
        return;
      }
#endif
    if (!strcmp(format, "Package delivered by truck: %d\n")) {
      emit(170, a);
      return;
    }
    if (!strcmp(format, "Package received by worker: %d\n")) {
      emit(171, a);
      return;
    }
    const char *formats[] = {"",
                             "ADC analog value = %d\n",
                             "ADC millivolts value = %d\n",
                             "Arduino Stack was set to %d bytes",
                             "\nSetup() - Free Stack Space: %d",
                             "\nLoop() - Free Stack Space: %d",
                             "This chip has %d cores\n",
                             "Current counter value: %u\n",
                             "I2C device found at address 0x%02X\n",
                             "endTransmission: %u\n",
                             "requestFrom: %u\n",
                             "onReceive[%d]: ",
                             "\nADC PIN %d data:",
                             "\n   Avg raw value = %d",
                             "\n   Avg millivolts value = %d"};
    for (u i = 1; i < sizeof formats / sizeof *formats; i++)
      if (!strcmp(format, formats[i])) {
        emit(3, i, a);
        return;
      }
    if (!strcmp(format, "%2d")) {
      emit(80, a);
      return;
    }
    if (!strcmp(format, "%4ld")) {
      emit(81, a);
      return;
    }
    if (!strcmp(format, "%2ld")) {
      emit(82, a);
      return;
    }
    if (!strcmp(format, "Scan done, elapsed time: %lu ms\n")) {
      emit(83, a);
      return;
    }
    abort();
  }
  void printf(const char *f, u a, u b) {
    if (!strcmp(f, " %d = %02x,")) {
      emit(192, a, b);
      return;
    }
    if (!strcmp(f, "Ext advertise: data_le: %d, data_status: %d \n")) {
      emit(156, a, b);
      return;
    }
    assert(!strcmp(f, "Error %d at address 0x%02X\n"));
    emit(5, a, b);
  }
  void printf(const char *f, const char *m, u b) {
    assert(!strcmp(f, "ESP32 Chip model = %s Rev %d\n") && !strcmp(m, "C3"));
    emit(6, 3, b);
  }
  void println() { emit(7); }
  void println(u n) { emit(8, n); }
  void println(const char *msg) {
    const char *web[] = {"Waiting for WIFI connection...",
                         "WiFi lost connection",
                         "your-ssid",
                         "[WiFi] SSID not found",
                         "[WiFi] Connection was lost",
                         "[WiFi] Scan is completed",
                         "[WiFi] WiFi is disconnected",
                         "[WiFi] WiFi is connected!",
                         "[WiFi] Disconnecting from WiFi!",
                         "[WiFi] Disconnected from WiFi!"};
    for (u i = 0; i < sizeof web / sizeof *web; i++)
      if (!strcmp(msg, web[i])) {
        emit(233, i);
        return;
      }
    const char *lan[] = {"ETH Started",         "ETH Connected",
                         "ETH Got IP",          "ETH Lost IP",
                         "ETH Disconnected",    "ETH Stopped",
                         "ETH status",          "unused",
                         "google.com",          "connection failed",
                         "closing connection\n"};
    for (u j = 0; j < 11; j++)
      if (!strcmp(msg, lan[j])) {
        emit(204, j);
        return;
      }
#if defined(CASE_TWAItransmit) || defined(CASE_TWAIreceive)
    const char *can[] = {
        "Driver installed",
        "Failed to install driver",
        "Driver started",
        "Failed to start driver",
        "CAN Alerts reconfigured",
        "Failed to reconfigure alerts",
        "Alert: TWAI controller has become error passive.",
        "Alert: A (Bit, Stuff, CRC, Form, ACK) error has occurred on the bus.",
        "Alert: The Transmission failed.",
        "Alert: The Transmission was successful.",
        "Message is in Extended Format",
        "Message is in Standard Format",
        "",
        "Alert: The RX queue is full causing a received frame to be lost."};
    for (u i = 0; i < sizeof can / sizeof *can; i++)
      if (!strcmp(msg, can[i])) {
        emit(190, i);
        return;
      }
#endif
    if (!strcmp(msg, "I2S simple tone")) {
      emit(172, 0);
      return;
    }
    if (!strcmp(msg, "Failed to initialize I2S!")) {
      emit(172, 1);
      return;
    }
    const char *ble[] = {
        "Starting BLE work!",
        "Characteristic defined! Now you can read it in your phone!",
        "Waiting a client connection to notify...",
        "start advertising",
        "*********",
        "1- Download and install an BLE scanner app in your phone",
        "2- Scan for BLE devices in the app",
        "3- Connect to MyESP32",
        "4- Go to CUSTOM CHARACTERISTIC in CUSTOM SERVICE and write something",
        "5- See the magic =)",
        "Scanning...",
        "Scan done!",
        "BLE4.2"};
    for (u i = 0; i < sizeof ble / sizeof *ble; i++)
      if (!strcmp(msg, ble[i])) {
        emit(153, i);
        return;
      }
    const char *names[] = {"",
                           "Scanning for I2C devices ...",
                           "No I2C devices found",
                           "onRequest",
                           "Restarting in 10 seconds...",
                           "Error occurred during reading data. Set Core Debug "
                           "Level to error or lower for more information.",
                           "start...",
                           "failed to initialize EEPROM",
                           " bytes read from Flash . Values are:",
                           "writing random n. in memory",
                           " bytes written on Flash . Values are:",
                           "----------------------------------",
                           "Starting SoftAP with FTM Responder support"};
    for (u i = 1; i < sizeof names / sizeof *names; i++)
      if (!strcmp(msg, names[i])) {
        emit(9, i);
        return;
      }
    const char *more[] = {
        "Connecting Wifi...",
        "",
        "WiFi connected",
        "IP address: ",
        "WiFi not connected!",
        "Waiting for SmartConfig.",
        "SmartConfig received.",
        "Waiting for WiFi",
        "WiFi Connected.",
        "............",
        "Setup done",
        "Scan start",
        "Scan done",
        "no networks found",
        " networks found",
        "Nr | SSID                             | RSSI | CH | Encryption",
        "\nScan done",
        "WiFi Scan has failed. Starting again.",
        "Loop running...",
        "Dual Antenna configuration failed!",
        "Dual Antenna configuration successfully done!",
        "scan start",
        "scan done",
        " ",
        "*",
        "WiFi Failed",
        "UDP connected",
        "running setup",
        "running main loop",
        "button pressed",
        " ms"};
    for (u i = 0; i < sizeof more / sizeof *more; i++)
      if (!strcmp(msg, more[i])) {
        emit(84, i);
        return;
      }
    abort();
  }
  void printf(const char *fmt, const char *a) {
    if (!strcmp(fmt, "[HTTP] GET... failed, error: %s\n")) {
      emit(221, std::stoul(a));
      return;
    }
    if (!strcmp(fmt, "ETH Got IP: '%s'\n")) {
      assert(!strcmp(a, "eth0"));
      emit(204, 11);
      return;
    }
#ifdef CASE_Mutex
    if (!strcmp(fmt, "%s\n")) {
      u first, second;
      bool right = strstr(a, "| ") != nullptr;
      if (strstr(a, "Starting")) {
        emit(165, right ? 0 : 1);
        return;
      }
      if (strstr(a, "Mismatch!")) {
        emit(166, right ? 0 : 1);
        return;
      }
      if (sscanf(a, right ? " | R: %u" : " R: %u", &first) == 1) {
        emit(167, right ? 0 : 1, first);
        return;
      }
      assert(sscanf(a, right ? " | %u <- %u" : " %u <- %u", &first, &second) ==
             2);
      emit(168 + (right ? 0 : 1), first, second);
      return;
    }
#endif
    if (!strcmp(fmt, "Advertised Device: %s \n")) {
      emit(155, std::stoul(a));
      return;
    }
    assert(!strcmp(fmt, "%-32.32s"));
    emit(85, std::stoul(a));
  }
  void print(const std::string &s) { emit(86, std::stoul(s)); }
  void write(byte *data, u n) {
    for (u j = 0; j < n; ++j)
      write(data[j]);
  }
  void print(const char *msg) {
    const char *web[] = {"[HTTP] begin...\n",
                         "[HTTP] GET...\n",
                         "[HTTP] connection closed or file end.\n",
                         "WiFi connected! IP address: ",
                         "[WiFi] Connecting to ",
                         "[WiFi] Failed - WiFi not connected! Reason: ",
                         "[WiFi] IP address: ",
                         "[WiFi] WiFi Status: ",
                         "[WiFi] Failed to connect to WiFi!"};
    for (u i = 0; i < sizeof web / sizeof *web; i++)
      if (!strcmp(msg, web[i])) {
        emit(222, i);
        return;
      }
    if (!strcmp(msg, "\nconnecting to ")) {
      emit(204, 7);
      return;
    }
    if (!strcmp(msg, "New value: ")) {
      emit(154, 0);
      return;
    }
    if (!strcmp(msg, "Received Value: ")) {
      emit(154, 1);
      return;
    }
    if (!strcmp(msg, "Devices found: ")) {
      emit(154, 2);
      return;
    }
    const char *words[] = {".",
                           "IP Address: ",
                           "Connected to ",
                           "IP address: ",
                           " | ",
                           "open",
                           "WEP",
                           "WPA",
                           "WPA2",
                           "WPA+WPA2",
                           "WPA2-EAP",
                           "WPA3",
                           "WPA2+WPA3",
                           "WAPI",
                           "unknown",
                           ": ",
                           " (",
                           ")",
                           "UDP Listening on IP: ",
                           "UDP Packet Type: ",
                           "Broadcast",
                           "Multicast",
                           "Unicast",
                           ", From: ",
                           ":",
                           ", To: ",
                           ", Length: ",
                           ", Data: ",
                           "loop time is = ",
                           "onTimer no. ",
                           " at "};
    for (u i = 0; i < sizeof words / sizeof *words; i++)
      if (!strcmp(msg, words[i])) {
        emit(87, i);
        return;
      }
    if (!strcmp(msg, " "))
      emit(56);
    else {
      assert(!strcmp(msg, "Chip ID: "));
      emit(13);
    }
  }
  void print(u n) { emit(57, n); }
  void write(u n) { emit(14, n); }
} Serial;
void analogReadResolution(u n) { emit(10, n); }
u analogRead(u p) {
  return emit(11, p, 0, (seed * 4095 + cycleNo * 41) & 4095);
}
u analogReadMilliVolts(u p) {
  return emit(12, p, 0, (seed * 31 + cycleNo * 9) % 3301);
}
#define SET_LOOP_TASK_STACK_SIZE(n)                                            \
  unsigned getArduinoLoopTaskStackSize() { return n; }
u uxTaskGetStackHighWaterMark(void *) {
  return emit(15, 0, 0, 13000 - 17 * seed - cycleNo);
}
struct System {
  uint64_t getEfuseMac() {
    return uint64_t(emit(16, 0, 0, (0x123456u * seed) & 0xffffff)) << 24;
  }
  const char *getChipModel() { return "C3"; }
  u getChipRevision() { return emit(17, 0, 0, seed); }
  u getChipCores() { return emit(18, 0, 0, 1); }
  void restart() { emit(23); }
} ESP;
static u persisted = 0xfffffffd;
struct Preferences {
  void begin(const char *ns, bool ro) {
    assert(!strcmp(ns, "my-app") && !ro);
    emit(19);
  }
  u getUInt(const char *key, u d) {
    assert(!strcmp(key, "counter") && !d);
    return emit(20, 0, 0, persisted);
  }
  void putUInt(const char *key, u n) {
    assert(!strcmp(key, "counter"));
    persisted = n;
    emit(21, n);
  }
  void end() { emit(22); }
};
struct Bus {
  u address, left;
  void (*receive)(int);
  void (*request)();
  void begin(u a = 0) { emit(24, a); }
  void beginTransmission(u a) {
    address = a;
    emit(25, a);
  }
  byte endTransmission(bool stop = true) {
    return emit(26, stop, 0,
                !seed                           ? 2
                : (address + cycleNo) % 17 == 0 ? 0
                : address % 31 == 0             ? 4
                                                : 2);
  }
  void printf(const char *fmt, u n) {
    assert(!strcmp(fmt, "Hello World! %lu"));
    emit(27, n);
  }
  byte requestFrom(u a, u n) {
    return emit(28, a, n, (seed * 4 + cycleNo) % 17);
  }
  void readBytes(byte *dst, u n) {
    for (u j = 0; j < n; j++)
      dst[j] = emit(29, j, 0, (j * 7 + seed) & 255);
  }
  void onReceive(void (*f)(int)) {
    receive = f;
    emit(31, 2);
  }
  void onRequest(void (*f)()) {
    request = f;
    emit(31, 3);
  }
  u available() { return emit(32, 0, 0, left); }
  u read() {
    assert(left);
    return emit(33, 0, 0, (seed + --left) & 255);
  }
  void print(u n) { emit(34, n); }
  void print(const char *msg) {
    assert(!strcmp(msg, " Packets."));
    emit(35);
  }
} Wire;
void log_print_buf(byte *p, u n) {
  for (u j = 0; j < n; j++)
    emit(30, p[j]);
}
#define OUTPUT 1
#define LOW 0
#define INPUT_PULLUP 2
static u pins[32];
void pinMode(u p, u mode) { emit(36, p, mode); }
void digitalWrite(u p, u v) {
  pins[p] = v;
  emit(37, p, v);
}
static u presses;
u digitalRead(u p) {
#ifdef CASE_WatchdogTimer
  pins[p] = presses == 0;
  if (presses)
    --presses;
#endif
  return emit(38, p, 0, pins[p]);
}
struct Ticker {
  static inline u next;
  u id = next++;
  void (*cb)() = nullptr;
  void (*cbchar)(char) = nullptr;
  char param = 0;
  void attach_ms(u ms, void (*fn)()) {
    cb = fn;
    emit(39, id, ms);
  }
  void attach_ms(u ms, void (*fn)(char), char v) {
    cbchar = fn;
    param = v;
    emit(40, id, (ms << 8) | byte(v));
  }
  void attach(float seconds, void (*fn)()) {
    attach_ms(u(seconds * 1000 + 0.5f), fn);
  }
  void once(float seconds, void (*fn)()) {
    cb = fn;
    emit(41, id, u(seconds * 1000 + 0.5f));
  }
  void detach() {
    cb = nullptr;
    emit(42, id);
  }
  void fire() {
    emit(0, id + 2);
    if (cb)
      cb();
    else if (cbchar)
      cbchar(param);
    else
      abort();
  }
};
#define ARDUINO_ISR_ATTR
#define ADC_11db 11
struct adc_continuous_data_t {
  u pin, avg_read_raw, avg_read_mvolts;
};
static adc_continuous_data_t adcdata[4];
static void (*adc_callback)();
void analogContinuousSetWidth(u w) { emit(43, w); }
void analogContinuousSetAtten(u a) { emit(44, a); }
void analogContinuous(byte *pins, u count, u samples, u rate,
                      void (*callback)()) {
  assert(count == 4);
  adc_callback = callback;
  for (u j = 0; j < count; j++) {
    assert(pins[j] == j + 1);
    adcdata[j].pin = pins[j];
  }
  emit(45, samples, rate);
}
void analogContinuousStart() { emit(46); }
void analogContinuousStop() { emit(47); }
bool analogContinuousRead(adc_continuous_data_t **out, u wait) {
  if (!emit(48, wait, 0, (seed + cycleNo) % 2))
    return false;
  for (u j = 0; j < 4; j++) {
    adcdata[j].avg_read_raw =
        emit(49, j, 0, (seed * 713 + cycleNo * 49 + j * 103) & 4095);
    adcdata[j].avg_read_mvolts =
        emit(50, j, 0, (seed * 333 + cycleNo * 74 + j * 211) % 3301);
  }
  *out = adcdata;
  return true;
}
struct Storage {
  byte data[64];
  bool begin(u n) { return emit(51, n, 0, seed != 0); }
  byte read(u i) { return emit(52, i, 0, data[i]); }
  void write(u i, u b) {
    data[i] = b;
    emit(53, i, b);
  }
  void commit() { emit(54); }
} EEPROM;
long random(long n) { return emit(55, n, 0, (seed * 913 + cycleNo * 571) % n); }
enum {
  WIFI_STA = 1,
  WIFI_AP_STA = 3,
  WL_CONNECTED = 3,
  WIFI_SCAN_FAILED = -2,
  WIFI_RX_ANT_AUTO = 0,
  WIFI_TX_ANT_AUTO = 0
};
enum {
  WIFI_AUTH_OPEN,
  WIFI_AUTH_WEP,
  WIFI_AUTH_WPA_PSK,
  WIFI_AUTH_WPA2_PSK,
  WIFI_AUTH_WPA_WPA2_PSK,
  WIFI_AUTH_WPA2_ENTERPRISE,
  WIFI_AUTH_WPA3_PSK,
  WIFI_AUTH_WPA2_WPA3_PSK,
  WIFI_AUTH_WAPI_PSK
};
static u ticks, attempts;
u millis() {
  ticks += 67;
  return emit(59, 0, 0, ticks);
}
struct WiFiMulti {
  u ap;
  void addAP(const char *name, const char *p) {
    if (!strcmp(name, "SSID")) {
      attempts = 0;
      emit(60, 0);
      return;
    }
    assert(name[13] == p[21]);
    emit(60, name[13] - '0');
  }
  void setStrictMode(bool b) { emit(223, b); }
  void setAllowOpenAP(bool b) { emit(224, b); }
  bool (*check)() = nullptr;
  void setConnectionTestCallbackFunc(bool (*f)()) {
    check = f;
    emit(225);
  }
  u run() {
#if defined(CASE_WiFiClientBasic) || defined(CASE_BasicHttpsClient)
    return emit(61, 0, 0, attempts++ >= seed ? 3 : 0);
#endif
    return emit(61, 0, 0, (seed + cycleNo) % 2 ? 3 : 0);
  }
};
struct NB {
  void begin(const char *name) {
    assert(!strcmp(name, "ESP"));
    emit(62);
  }
} NBNS;
struct WifiStub {
  void mode(u m) {
    attempts = 0;
    emit(63, m);
  }
  void begin(const char *, const char *) { emit(64); }
  u localIP() { return emit(65, 0, 0, 0x0a000001 + seed); }
  void beginSmartConfig() { emit(66); }
  bool smartConfigDone() { return emit(67, 0, 0, attempts++ >= seed); }
  int status() { return emit(68, 0, 0, attempts++ >= seed + 2 ? 3 : 0); }
  void (*event)(u) = nullptr;
  void onEvent(void (*f)(u)) {
    event = f;
    emit(226);
  }
  bool disconnect(bool a, bool b = false) { return emit(227, a, b, seed != 0); }
  void disconnect() { emit(69); }
  int scanNetworks(bool async = false, bool hidden = false,
                   bool passive = false, u ms = 0) {
    assert(!passive);
    return emit(70, async + 2 * hidden, ms, (cycleNo + seed) % 5);
  }
  void scanDelete() { emit(71); }
  void setScanActiveMinTime(u ms) { emit(72, ms); }
  int scanComplete() { return int(emit(73, 0, 0, int(cycleNo + seed) - 2)); }
  bool setDualAntennaConfig(u a, u b, int c, int d) {
    assert(!c && !d);
    return emit(74, a, b, seed % 2);
  }
  std::string SSID(u n) {
    return std::to_string(emit(75, n, 0, seed * 10 + n));
  }
  int RSSI(u n) { return int(emit(76, n, 0, -35 - n)); }
  int channel(u n) { return emit(77, n, 0, n + 1); }
  u encryptionType(u n) { return emit(78, n, 0, (n + cycleNo + seed) % 10); }
  int waitForConnectResult() { return emit(79, 0, 0, 3); }
  void softAP(const char *name, const char *pass, u channel, u hidden,
              u clients, bool ftm) {
    assert(strlen(name) > 0 && strlen(pass) > 0 && !hidden && ftm);
    emit(58, channel, clients);
  }
} WiFi;
struct IPAddress {
  u v;
  explicit IPAddress(u a) : v(a) {}
  IPAddress() : v(0) {}
  IPAddress(u a, u b, u c, u d) : v((a << 24) | (b << 16) | (c << 8) | d) {}
};
struct AsyncUDPPacket {
  byte payload[16];
  bool isBroadcast() { return emit(88, 0, 0, cycleNo % 3 == 0); }
  bool isMulticast() { return emit(89, 0, 0, cycleNo % 3 == 1); }
  u remoteIP() { return emit(90, 0, 0, 0xc0a80100 + seed); }
  u remotePort() { return emit(91, 0, 0, 10000 + seed); }
  u localIP() { return emit(92, 0, 0, 0xc0a80200 + seed); }
  u localPort() { return emit(93, 0, 0, 1234); }
  u length() { return (seed * 4 + cycleNo) % 17; }
  byte *data() { return payload; }
  void printf(const char *fmt, u n) {
    assert(!strcmp(fmt, "Got %u bytes of data"));
    emit(94, n);
  }
};
struct AsyncUDP {
  void (*cb)(AsyncUDPPacket);
  bool connect(IPAddress addr, u port) {
    cb = nullptr;
    return emit(95, addr.v, port, seed != 0);
  }
  bool listen(u port) {
    cb = nullptr;
    return emit(96, port, 0, seed != 0);
  }
  bool listenMulticast(IPAddress addr, u port) {
    cb = nullptr;
    return emit(97, addr.v, port, seed != 0);
  }
  void onPacket(void (*f)(AsyncUDPPacket)) {
    cb = f;
    emit(98);
  }
  void print(const char *msg) {
    emit(99, !strcmp(msg, "Hello Server!") ? 1
             : !strcmp(msg, "Hello!")      ? 2
                                           : 3);
  }
  void broadcastTo(const char *msg, u port) {
    assert(!strcmp(msg, "Anyone here?"));
    emit(100, port);
  }
  void broadcast(const char *msg) {
    assert(!strcmp(msg, "Anyone here?"));
    emit(101);
  }
};
enum { HIGH = 1, MSBFIRST = 1, SPI_MODE0 = 0, FSPI = 1, HSPI = 2 };
struct SPISettings {
  u hz;
  SPISettings(u clock, u order, u mode) : hz(clock) {
    assert(order == MSBFIRST && mode == SPI_MODE0);
  }
};
struct SPIClass {
  u bus;
  SPIClass(u n) : bus(n) {}
  void begin() { emit(103, bus); }
  u pinSS() { return emit(104, bus, 0, bus == 1 ? 5 : 15); }
  void beginTransaction(SPISettings s) { emit(105, bus, s.hz); }
  void transfer(byte data) { emit(106, bus, data); }
  void endTransaction() { emit(107, bus); }
};
void spiCommand(SPIClass *, byte);
struct hw_timer_t {
  void (*callback)();
} hw;
hw_timer_t *timerBegin(u hz) {
  emit(108, hz);
  return &hw;
}
void timerAttachInterrupt(hw_timer_t *t, void (*callback)()) {
  emit(109);
  t->callback = callback;
}
void timerAlarm(hw_timer_t *, u ticks, bool repeat, u n) {
  assert(!n);
  emit(110, ticks, repeat);
}
void timerEnd(hw_timer_t *) {
  emit(111);
  hw.callback = nullptr;
}
void timerWrite(hw_timer_t *, u t) { emit(112, t); }
void ets_printf(const char *msg) {
  assert(!strcmp(msg, "reboot\n"));
  emit(113);
}
void esp_restart() { emit(23); }
#ifdef CASE_RepeatTimer
using SemaphoreHandle_t = bool *;
using portMUX_TYPE = int;
#define portMUX_INITIALIZER_UNLOCKED 0
#define pdTRUE 1
#define portENTER_CRITICAL_ISR(p) emit(114)
#define portEXIT_CRITICAL_ISR(p) emit(115)
#define portENTER_CRITICAL(p) emit(116)
#define portEXIT_CRITICAL(p) emit(117)
bool semaphore;
bool *xSemaphoreCreateBinary() {
  semaphore = false;
  emit(118);
  return &semaphore;
}
void xSemaphoreGiveFromISR(bool *s, void *) {
  *s = true;
  emit(119);
}
u xSemaphoreTake(bool *s, u wait) {
  u val = *s;
  *s = false;
  return emit(120, wait, 0, val);
}
#endif
#ifdef CASE_Simple_tone
enum i2s_data_bit_width_t { I2S_DATA_BIT_WIDTH_16BIT = 16 };
enum i2s_mode_t { I2S_MODE_STD };
enum i2s_slot_mode_t { I2S_SLOT_MODE_STEREO };
struct I2SClass {
  void setPins(u a, u b, u c) {
    assert(c == 26);
    emit(173, a, b);
  }
  bool begin(i2s_mode_t m, u rate, i2s_data_bit_width_t bits,
             i2s_slot_mode_t slot) {
    assert(m == I2S_MODE_STD && slot == I2S_SLOT_MODE_STEREO);
    return emit(174, rate, bits, 1);
  }
  void write(byte value) { emit(175, value); }
};
#endif
