#if defined(CASE_WiFiTelnetToSerial) || defined(CASE_WiFiClientEnterprise)
struct StreamLog : Console {
  void println() { emit(7); }
  void println(u n) { emit(8, n); }
  void println(const char *s) {
    const char *labels[] = {"\nConnecting",
                            "Connecting Wifi ",
                            "",
                            "WiFi connect failed",
                            " 23' to connect",
                            "available broken",
                            "WiFi not connected!",
                            "eduroam",
                            "WiFi connected",
                            "IP address set: ",
                            "Wifi is still connected with IP: ",
                            "arduino.php5.sk",
                            "Connection unsuccessful"};
    for (u i = 0; i < 13; i++)
      if (!strcmp(s, labels[i])) {
        emit(491, i);
        return;
      }
    abort();
  }
  void println(String s) { emit(492, std::stoul(s)); }
  void print(const char *s) { emit(493, s[0], strlen(s)); }
  void print(u v) { emit(494, v); }
} streamLog;
#define Serial streamLog
#ifdef CASE_WiFiTelnetToSerial
struct NetworkClient {
  bool open = false;
  u left = 0;
  operator bool() { return open; }
  bool connected() { return emit(495, 0, 0, cycleNo != 3); }
  u available() { return emit(496, 0, 0, left); }
  u read() {
    assert(left);
    return emit(497, 0, 0, 11 + --left);
  }
  void write(byte *p, u n) {
    for (u j = 0; j < n; j++)
      emit(498, j, p[j]);
  }
  void stop() {
    open = false;
    emit(499);
  }
  u remoteIP() { return emit(500, 0, 0, 1000 + seed); }
};
struct NetworkServer {
  u port;
  NetworkServer(u n) : port(n) {}
  void begin() { emit(316, port); }
  void setNoDelay(bool b) { emit(501, b); }
  bool hasClient() { return emit(502, 0, 0, cycleNo != 2); }
  NetworkClient accept() {
    return {bool(emit(503, 0, 0, seed != 3)), seed + 1};
  }
};
#define server streamServer
struct {
  u left;
  void begin(u n) { emit(504, n); }
  u available() { return emit(505, 0, 0, left); }
  void write(u b) { emit(506, b); }
  void readBytes(byte *p, u n) {
    assert(n == left);
    left = 0;
    for (u j = 0; j < n; j++)
      p[j] = emit(507, j, 0, seed * 20 + j);
  }
} Serial1;
struct Multi : WiFiMulti {
  u calls = 0;
  void addAP(const char *s, const char *p) {
    if (*s == '*') {
      calls = 0;
      emit(60, 1);
    } else
      WiFiMulti::addAP(s, p);
  }
  u run() { return emit(61, 0, 0, calls++ < seed || cycleNo == 4 ? 0 : 3); }
};
#define WiFiMulti Multi
#else
enum { WPA2_AUTH_PEAP = 1 };
struct Enterprise : WifiStub {
  u wait = 0;
  void begin(const char *, u method, const char *, const char *, const char *) {
    wait = seed;
    emit(508, method);
  }
  void begin(const char *) { emit(509); }
  u status() {
    bool busy = wait != 0;
    if (busy)
      --wait;
    return emit(68, 0, 0, busy ? 0 : 3);
  }
} enterprise;
#define WiFi enterprise
struct NetworkClient {
  u line = 0;
  bool connect(const char *, u port) {
    return emit(510, port, 0, cycleNo != 1);
  }
  void print(String s) {
    assert(s.find("GET /rele/rele1.txt HTTP/1.1") == 0);
    emit(511);
  }
  bool connected() { return emit(512, 0, 0, line <= seed); }
  String readStringUntil(char c) {
    u n = emit(513, c, 0, line++ == seed ? 0 : cycleNo + 10);
    return n ? std::to_string(n) : "\r";
  }
};
#endif
#endif
