#if defined(CASE_ESP_NOW_Broadcast_Master) ||                                  \
    defined(CASE_ESP_NOW_Broadcast_Slave) || defined(CASE_ESP_NOW_Serial)
#include <vector>
using wifi_interface_t = u;
enum { WIFI_IF_STA, WIFI_AP = 2, WIFI_SECOND_CHAN_NONE = 0 };
struct Radio : WifiStub {
  struct Mode {
    bool started() { return emit(276, 0, 0, attempts++ >= seed); }
  } STA;
  struct APMode {
    bool started() { return emit(277, 0, 0, 0); }
  } AP;
  void setChannel(u ch, u side = 0) { emit(275, ch, side); }
  String macAddress() { return std::to_string(emit(278, 0, 0, seed + 17)); }
  String softAPmacAddress() { abort(); }
} radio;
#define WiFi radio
struct esp_now_recv_info_t {
  byte src_addr[6], des_addr[6];
};
struct {
  byte BROADCAST_ADDR[6] = {255, 255, 255, 255, 255, 255};
  bool begin() { return emit(279, 0, 0, 1); }
  u getVersion() { return 2; }
  u getMaxDataLen() { return 250; }
  void (*cb)(const esp_now_recv_info_t *, const byte *, int, void *);
  void onNewPeer(decltype(cb) f, void *) {
    cb = f;
    emit(280);
  }
} ESP_NOW;
#define MACSTR "%d"
#define MAC2STR(p) u((p)[0])
void log_e(const char *) { emit(281); }
void log_v(const char *, u n) { emit(282, n); }
void log_v(const char *) { emit(283); }
u message(const char *s) {
  assert(!strncmp(s, "Hello, World! #", 15));
  return std::stoul(s + 15);
}
struct ESP_NOW_Peer {
  byte mac[6];
  ESP_NOW_Peer(const byte *p, u channel, u iface, const byte *) {
    assert(channel == 6 && !iface);
    memcpy(mac, p, 6);
  }
  void remove() {}
  byte *addr() { return mac; }
  bool add() { return emit(284, mac[0], 0, mac[0] != 3); }
  bool send(const byte *p, u len) {
    return emit(285, message((const char *)p), len, (seed + cycleNo) % 3 != 0);
  }
};
struct MacAddress {
  MacAddress(std::initializer_list<byte> v) { assert(v.size() == 6); }
};
struct ESP_NOW_Serial_Class {
  ESP_NOW_Serial_Class(MacAddress, u ch, u iface) { assert(ch == 1 && !iface); }
  void begin(u baud) { emit(286, baud); }
  u rx = 0, tx = 0;
  u available() { return emit(287, 0, 0, rx); }
  u read() {
    assert(rx);
    return emit(288, 0, 0, seed * 40 + --rx);
  }
  u availableForWrite() { return emit(289, 0, 0, tx); }
  u write(u v) {
    assert(tx);
    --tx;
    return emit(290, v, 0, seed != 2);
  }
};
struct NowConsole : Console {
  void println(String s) {
    emit(291, std::stoul(s.substr(s.find_last_of(' ') + 1)));
  }
  void println(const char *s) {
    const char *labels[] = {
        "ESP-NOW Example - Broadcast Master",
        "ESP-NOW Example - Broadcast Slave",
        "Wi-Fi parameters:",
        "  Mode: STA",
        "Setup complete. Broadcasting messages every 5 seconds.",
        "Setup complete. Waiting for a master to broadcast a message...",
        "Failed to broadcast message",
        "Registering the peer as a master",
        "Failed to register the new master",
        "Station",
        "ESP-NOW communication starting...",
        "You can now send data to the peer device using the Serial Monitor.\n",
        "Failed to send data",
        "Failed to initialize ESP-NOW",
        "Reeboting in 5 seconds...",
        "Failed to initialize broadcast peer",
        "Reebooting in 5 seconds..."};
    for (u i = 0; i < sizeof(labels) / sizeof(*labels); i++)
      if (!strcmp(s, labels[i])) {
        emit(292, i);
        return;
      }
    abort();
  }
  void println(int n) { emit(8, n); }
  void print(const char *s) { emit(293, *s); }
  void printf(const char *, int channel) { emit(294, channel); }
  void printf(const char *, u a, u b) { emit(295, a, b); }
  void printf(const char *, char *data) { emit(296, message(data)); }
  void printf(const char *, u mac) { emit(297, mac); }
  void printf(const char *, u mac, size_t count) { emit(298, mac, count); }
  void printf(const char *, size_t count) { emit(299, count); }
  void printf(const char *, size_t i, u mac) { emit(300, i, mac); }
  void printf(const char *, u mac, const char *kind) {
    emit(301, mac, *kind == 'b');
  }
  u left = 0;
  u available() { return emit(253, 0, 0, left); }
  u read() {
    assert(left);
    return emit(254, 0, 0, cycleNo * 20 + --left);
  }
} nowConsole;
#define Serial nowConsole
// Observe only the initialized string prefix of the fixed-size radio frame.
int formatFrame(char *p, size_t n, const char *fmt, u counter) {
  assert(!strcmp(fmt, "Hello, World! #%lu"));
  return std::snprintf(p, n, fmt, (unsigned long)counter);
}
#define snprintf formatFrame
#endif
