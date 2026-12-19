#if defined(CASE_WiFiExtender) || defined(CASE_ETH_WIFI_BRIDGE) ||             \
    defined(CASE_CaptivePortal)
using arduino_event_id_t = u;
struct arduino_event_info_t {
  struct {
    struct {
      u addr;
    } ip;
  } wifi_ap_staipassigned;
};
enum {
  ARDUINO_EVENT_WIFI_STA_START,
  ARDUINO_EVENT_WIFI_STA_CONNECTED,
  ARDUINO_EVENT_WIFI_STA_GOT_IP,
  ARDUINO_EVENT_WIFI_STA_LOST_IP,
  ARDUINO_EVENT_WIFI_STA_DISCONNECTED,
  ARDUINO_EVENT_WIFI_STA_STOP,
  ARDUINO_EVENT_ETH_START = 0,
  ARDUINO_EVENT_ETH_CONNECTED,
  ARDUINO_EVENT_ETH_GOT_IP,
  ARDUINO_EVENT_ETH_LOST_IP,
  ARDUINO_EVENT_ETH_DISCONNECTED,
  ARDUINO_EVENT_ETH_STOP,
  ARDUINO_EVENT_WIFI_AP_START,
  ARDUINO_EVENT_WIFI_AP_STACONNECTED,
  ARDUINO_EVENT_WIFI_AP_STADISCONNECTED,
  ARDUINO_EVENT_WIFI_AP_STAIPASSIGNED,
  ARDUINO_EVENT_WIFI_AP_PROBEREQRECVED,
  ARDUINO_EVENT_WIFI_AP_STOP,
  ESP_NETIF_STARTED_BIT = 1,
  ETH_PHY_W5500 = 2
};
void onEvent(u, arduino_event_info_t);
struct {
  void (*cb)(u, arduino_event_info_t);
  void onEvent(decltype(cb) f) {
    cb = f;
    emit(408);
  }
} Network;
struct SPIBus {
  void begin(u a, u b, u c) {
    assert(c == 13);
    emit(409, a, b);
  }
} SPI;
struct Interface {
  u id;
  void begin() { emit(410); }
  void begin(u type, u addr, u cs, u irq, u rst, SPIBus &) {
    assert(type == 2 && addr == 1 && rst == 5);
    emit(411, cs, irq);
  }
  void config(IPAddress a, IPAddress b, IPAddress c, IPAddress d, IPAddress e) {
    assert(a.v == b.v && c.v == 0xffffff00 && d.v == a.v + 1);
    emit(412, a.v, e.v);
  }
  void create(const char *s, const char *p = nullptr) {
    emit(413, p != nullptr, *s);
  }
  void enableDhcpCaptivePortal() { emit(414); }
  bool waitStatusBits(u bit, u n) { return emit(415, bit, n, seed != 0); }
  void enableNAPT(bool flag) { emit(416, flag); }
} ETH{2};
struct AccessRadio : WifiStub {
  Interface AP{0}, STA{1};
} accessRadio;
#define WiFi accessRadio
struct AccessConsole : Console {
  void println(Interface a) { emit(417, a.id); }
  void println(IPAddress a) { emit(418, a.v); }
  void print(const char *s) {
    assert(!strcmp(s, "AP STA IP Assigned: "));
    emit(419);
  }
  void println(const char *s) {
    const char *labels[] = {"STA Started",
                            "STA Connected",
                            "STA Got IP",
                            "STA Lost IP",
                            "STA Disconnected",
                            "STA Stopped",
                            "AP Started",
                            "AP STA Connected",
                            "AP STA Disconnected",
                            "AP Probe Request Received",
                            "AP Stopped",
                            "Failed to start AP!",
                            "Started DNS server in captive portal-mode",
                            "Err: Can't start DNS server!",
                            "ETH Started",
                            "ETH Connected",
                            "ETH Got IP",
                            "ETH Lost IP",
                            "ETH Disconnected",
                            "ETH Stopped"};
    for (u i = 0; i < 20; i++)
      if (!strcmp(s, labels[i])) {
        emit(420, i);
        return;
      }
    abort();
  }
} accessConsole;
#define Serial accessConsole
struct DNSServer {
  bool start() { return emit(421, 0, 0, seed % 2); }
};
struct WebServer {
  void (*handlers[3])();
  u port;
  WebServer(u n) : port(n) {}
  void on(const char *s, void (*fn)()) {
    u i = !strcmp(s, "/portal");
    handlers[i] = fn;
    emit(422, i);
  }
  void onNotFound(void (*fn)()) {
    handlers[2] = fn;
    emit(422, 2);
  }
  void begin() { emit(423, port); }
  void handleClient() {
    u i = emit(424, 0, 0, (seed + cycleNo) % 4);
    if (i < 3)
      handlers[i]();
  }
  void sendHeader(const char *s, const char *v) {
    assert(!strcmp(s, "Location") && !strcmp(v, "/portal"));
    emit(425);
  }
  void send(u code, const char *mime, const char *body) {
    assert(*body);
    emit(426, code, !strcmp(mime, "text/html"));
  }
};
#define server portalServer
#endif
