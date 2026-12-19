#if defined(CASE_ETH_TLK110) || defined(CASE_ETH_LAN8720) ||                   \
    defined(CASE_ETH_W5500_Arduino_SPI) || defined(CASE_ETH_W5500_IDF_SPI)
#define ETHERNET_CASE
#define CONFIG_IDF_TARGET_ESP32P4 1
using arduino_event_id_t = u;
struct arduino_event_info_t {
  struct {
    void *esp_netif;
  } got_ip;
};
enum {
  ARDUINO_EVENT_ETH_START,
  ARDUINO_EVENT_ETH_CONNECTED,
  ARDUINO_EVENT_ETH_GOT_IP,
  ARDUINO_EVENT_ETH_LOST_IP,
  ARDUINO_EVENT_ETH_DISCONNECTED,
  ARDUINO_EVENT_ETH_STOP
};
enum {
  ETH_PHY_TLK110 = 1,
  ETH_PHY_W5500 = 2,
  SPI2_HOST = 2,
  EMAC_CLK_EXT_IN = 3
};
const char *esp_netif_get_desc(void *) { return "eth0"; }
struct Events {
  void (*simple)(u);
  void (*full)(u, arduino_event_info_t);
  void onEvent(void (*fn)(u)) {
    simple = fn;
    emit(193, 1);
  }
  void onEvent(void (*fn)(u, arduino_event_info_t)) {
    full = fn;
    emit(193, 2);
  }
  void dispatch(u n) {
    emit(0, 2, n);
    if (simple)
      simple(n);
    else
      full(n, {});
  }
} Network;
struct SpiEthernet {
  void begin(u a, u b, u c) {
    assert(c == 13);
    emit(194, a, b);
  }
} SPI;
struct Ethernet {
  void begin() { emit(195); }
  void begin(u type, u addr, u mdc, u mdio, u power, u clock) {
    assert(mdc == 31 && mdio == 52 && power == 51 && clock == 3);
    emit(195, type, addr);
  }
  void begin(u type, u addr, u cs, u irq, u rst, SpiEthernet &) {
    assert(cs == 15 && irq == 4 && rst == 5);
    emit(195, type, addr);
  }
  void begin(u type, u addr, u cs, u irq, u rst, u host, u clk, u miso,
             u mosi) {
    assert(host == 2 && clk == 14 && miso == 12 && mosi == 13 && cs == 15 &&
           irq == 4 && rst == 5);
    emit(196, type, addr);
  }
  void setHostname(const char *name) { emit(197, !strcmp(name, "esp32-eth0")); }
  operator const char *() const { return "ETH status"; }
} ETH;
struct NetworkClient {
  u n = 0, polls = 0;
  bool connect(const char *host, u port) {
    assert(!strcmp(host, "google.com"));
    return emit(198, port, 0, seed != 0);
  }
  void printf(const char *f, const char *host) {
    assert(!strcmp(f, "GET / HTTP/1.1\r\nHost: %s\r\n\r\n") &&
           !strcmp(host, "google.com"));
    emit(199);
    n = seed * 2;
  }
  bool connected() { return emit(200, 0, 0, polls < 4); }
  u available() { return emit(201, 0, 0, ++polls >= seed ? n : 0); }
  u read() {
    assert(n);
    return emit(202, 0, 0, 65 + --n);
  }
  void stop() { emit(203); }
};
#endif
