#if defined(CASE_WiFiAccessPoint) || defined(CASE_SimpleWiFiServer)
#define server webListener
struct Line : std::string {
  using std::string::string;
  bool endsWith(const char *s) {
    size_t n = strlen(s);
    return size() >= n && compare(size() - n, n, s) == 0;
  }
};
#define String Line
struct ServerConsole : Console {
  void println() { emit(7); }
  void println(u v) { emit(8, v); }
  void println(IPAddress a) { emit(8, a.v); }
  void println(const char *s) {
    const char *labels[] = {"yourssid",
                            "",
                            "WiFi connected.",
                            "IP address: ",
                            "Configuring access point...",
                            "Server started",
                            "New Client.",
                            "Client Disconnected."};
    for (u i = 0; i < 8; i++)
      if (!strcmp(s, labels[i])) {
        emit(305, i);
        return;
      }
    abort();
  }
  void print(const char *s) { emit(306, *s); }
} serverConsole;
#define Serial serverConsole
void log_e(const char *) { abort(); }
struct AP : WifiStub {
  bool softAP(const char *, const char *) { return emit(307, 0, 0, 1); }
  IPAddress softAPIP() {
    emit(308);
    return {192, 168, 4, 1};
  }
} ap;
#define WiFi ap
struct NetworkClient {
  std::string request;
  u pos = 0, polls = 0;
  operator bool() { return !request.empty(); }
  bool connected() { return emit(309, 0, 0, pos < request.size()); }
  bool available() { return emit(310, 0, 0, ++polls % 3 != 0); }
  char read() { return emit(311, 0, 0, request.at(pos++)); }
  void println() { emit(312); }
  void println(const char *s) {
    assert(!strcmp(s, "HTTP/1.1 200 OK") ||
           !strcmp(s, "Content-type:text/html"));
    emit(313, *s);
  }
  void print(const char *s) {
    assert(strstr(s, "/H") || strstr(s, "/L"));
    emit(314, strstr(s, "/H") != nullptr, strstr(s, "pin 5") != nullptr);
  }
  void stop() { emit(315); }
};
struct NetworkServer {
  u port;
  NetworkServer(u n) : port(n) {}
  void begin() { emit(316, port); }
  NetworkClient accept() {
    const char *requests[] = {"", "GET /H HTTP/1.1\r\nHost: local\r\n\r\n",
                              "GET /L\n\n", "GET /other\r\n\r\n", "GET /H"};
    auto s = requests[(seed + cycleNo) % 5];
    emit(317, 0, 0, *s != 0);
    return {s};
  }
};
#endif
