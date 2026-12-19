#if defined(CASE_WiFiClientBasic) || defined(CASE_WiFiClientStaticIP) ||       \
    defined(CASE_BasicHttpsClient)
#include <ctime>
struct ClientConsole : Console {
  static u label(const char *s) {
    const char *messages[] = {"Waiting for WiFi... ",
                              ".",
                              "",
                              "WiFi connected",
                              "IP address: ",
                              "Connecting to ",
                              "192.168.1.10",
                              "Connection failed.",
                              "Waiting 5 seconds before retrying...",
                              "client.available() timed out ",
                              "Closing connection.",
                              "Waiting 5 seconds before restarting...",
                              "STA Failed to configure",
                              "your_network_name",
                              "WiFi connected!",
                              "ESP Mac Address: ",
                              "Subnet Mask: ",
                              "Gateway IP: ",
                              "DNS: ",
                              "connecting to ",
                              "example.com",
                              "connection failed",
                              "Requesting URL: ",
                              "/index.html",
                              ">>> Client Timeout !",
                              "closing connection",
                              "Waiting for WiFi to connect...",
                              " connected",
                              "Waiting for NTP time sync: ",
                              "Current time: ",
                              "[HTTPS] begin...\n",
                              "[HTTPS] GET...\n",
                              "Waiting 10s before the next round...",
                              "Unable to create client"};
    for (u i = 0; i < sizeof(messages) / sizeof(*messages); i++)
      if (!strcmp(s, messages[i]))
        return i;
    abort();
  }
  void print(const char *s) { emit(255, label(s)); }
  void println(const char *s) { emit(256, label(s)); }
  void println() { emit(7); }
  void println(u v) { emit(8, v); }
  void println(String s) { emit(218, std::stoul(s)); }
  void print(String s) { emit(257, std::stoul(s)); }
  void printf(const char *, int code) { emit(220, code); }
  void printf(const char *, const char *error) { emit(221, std::stoul(error)); }
  void printf(const char *) { emit(258); }
} clientConsole;
#define Serial clientConsole
struct Station : WifiStub {
  bool config(IPAddress a, IPAddress b, IPAddress c, IPAddress d, IPAddress e) {
    assert(a.v == 0xc0a81f73 && b.v == 0xc0a81f01 && c.v == 0xffff0000 &&
           d.v == 0x08080808 && e.v == 0x08080404);
    attempts = 0;
    return emit(259, 0, 0, seed != 1);
  }
  u macAddress() { return emit(260, 0, 0, seed + 100); }
  u subnetMask() { return emit(261, 0, 0, 0xffff0000); }
  u gatewayIP() { return emit(262, 0, 0, 0xc0a81f01); }
  u dnsIP() { return emit(263, 0, 0, 0x08080808); }
} station;
#define WiFi station
#ifdef CASE_BasicHttpsClient
#define F(x) x
u syncs;
void configTime(int, int, const char *) {
  syncs = 0;
  emit(264);
}
time_t simTime(void *) {
  return emit(265, 0, 0, syncs++ < seed ? 0 : 1710000000 + seed);
}
#define time simTime
void yield() { emit(266); }
u clockSecs;
void decodeUTC(time_t *p, tm *) {
  clockSecs = *p;
  emit(267, *p);
}
#define gmtime_r decodeUTC
String formattedUTC(tm *) { return std::to_string(clockSecs); }
#define asctime formattedUTC
struct NetworkClientSecure {
  void setCACert(const char *c) {
    assert(strstr(c, "BEGIN CERTIFICATE"));
    emit(268);
  }
};
struct SecureRequest : HTTPClient {
  bool begin(NetworkClientSecure &, const char *url) {
    assert(!strcmp(url, "https://jigsaw.w3.org/HTTP/connection.html"));
    return emit(269, 0, 0, seed != 4);
  }
};
#define HTTPClient SecureRequest
#else
struct NetworkClient {
  u polls = 0, left = 0;
  bool connect(const char *host, u port) {
    assert(!strcmp(host, port == 80 ? "example.com" : "192.168.1.10"));
    return emit(270, port, 0, seed != 0);
  }
  void print(String s) {
    assert(s == "GET /index.html HTTP/1.1\n\n" ||
           s == "GET /index.html HTTP/1.1\r\nHost: example.com\r\nConnection: "
                "close\r\n\r\n");
    left = seed;
    emit(271, s.size() > 30);
  }
  u available() {
    return emit(272, 0, 0, (seed == 4 || polls++ < seed) ? 0 : left);
  }
  String readStringUntil(char c) {
    assert(left);
    return std::to_string(emit(273, c, 0, 100 + --left));
  }
  void stop() { emit(274); }
};
#endif
#endif
