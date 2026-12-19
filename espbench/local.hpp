#if defined(CASE_mDNS_SD_Extended) || defined(CASE_mDNS_Web_Server)
void browseService(const char *, const char *);
u serviceID(const char *s) {
  const char *list[] = {"http",       "arduino", "workstation", "smb",
                        "afpovertcp", "ftp",     "ipp",         "printer"};
  for (u i = 0; i < 8; i++)
    if (!strcmp(s, list[i]))
      return i;
  abort();
}
struct {
  bool begin(const char *s) { return emit(447, !strcmp(s, "esp32"), 0, 1); }
  void addService(const char *s, const char *t, u port) {
    assert(!strcmp(t, "tcp"));
    emit(448, serviceID(s), port);
  }
  int queryService(const char *s, const char *t) {
    assert(!strcmp(t, "tcp"));
    auto k = serviceID(s);
    return emit(449, k, 0, (seed + cycleNo + k) % 3);
  }
  u instanceName(u i) { return emit(450, i, 0, 10 + i + seed); }
  u hostname(u i) { return emit(451, i, 0, 20 + i + seed); }
  u address(u i) { return emit(452, i, 0, 0xc0000201 + i); }
  u port(u i) { return emit(453, i, 0, 8000 + i); }
} MDNS;
struct Request : std::string {
  using std::string::string;
  Request(std::string s) : std::string(s) {}
  Request(u n) : std::string(std::to_string(n)) {}
  int indexOf(char c, u i = 0) {
    auto k = find(c, i);
    return k == npos ? -1 : int(k);
  }
  Request substring(u i, u j) { return substr(i, j - i); }
};
struct LocalConsole : Console {
  void println() { emit(7); }
  void println(u n) { emit(8, n); }
  void println(const char *s) {
    const char *list[] = {"",
                          "...",
                          "............",
                          "no services found",
                          " service(s) found",
                          ")",
                          "mDNS responder started",
                          "TCP server started",
                          "New client",
                          "Sending 200",
                          "Sending 404",
                          "Done with client"};
    for (u i = 0; i < 12; i++)
      if (!strcmp(s, list[i])) {
        emit(454, i);
        return;
      }
    abort();
  }
  void println(Request s) {
    emit(455, s.size());
    for (u j = 0; j < s.size(); j++)
      emit(456, j, s[j]);
  }
  void print(const char *s) {
    const char *list[] = {
        ".", "Connected to ",     "IP address: ", "  ", ": ", " - ", " (",
        ":", "Invalid request: ", "Request: "};
    for (u i = 0; i < 10; i++)
      if (!strcmp(s, list[i])) {
        emit(457, i);
        return;
      }
    abort();
  }
  void print(u n) { emit(458, n); }
  void printf(const char *, const char *s, const char *t) {
    assert(!strcmp(t, "tcp"));
    emit(459, serviceID(s));
  }
} localConsole;
#define Serial localConsole
#ifdef CASE_mDNS_Web_Server
struct LocalIP {
  u v;
  LocalIP(u a) : v(a) {}
  u operator[](u i) { return (v >> (24 - 8 * i)) & 255; }
};
#define IPAddress LocalIP
#define String Request
struct NetworkClient {
  u id, polls = 0;
  operator bool() { return id != 0; }
  bool connected() { return emit(460, 0, 0, 1); }
  bool available() { return emit(461, 0, 0, polls++ >= seed); }
  Request readStringUntil(char c) {
    assert(c == 13);
    const char *lines[] = {"", "GET / HTTP/1.1", "GET /x HTTP/1.1", "broken",
                           "GET /"};
    Request s = lines[id];
    emit(462, 0, 0, s.size());
    for (u i = 0; i < s.size(); i++)
      emit(463, i, 0, s[i]);
    return s;
  }
  void print(Request s) {
    if (s == "HTTP/1.1 404 Not Found\r\n\r\n") {
      emit(464, 404);
      return;
    }
    assert(s == "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\n\r\n<!DOCTYPE "
                "HTML>\r\n<html>Hello from ESP32 at 10.0.0." +
                    std::to_string(seed + 1) + "</html>\r\n\r\n");
    emit(464, 200, 0x0a000001 + seed);
  }
  void stop() { emit(465); }
};
struct NetworkServer {
  u port;
  NetworkServer(u p) : port(p) {}
  void begin() { emit(316, port); }
  NetworkClient accept() {
    u id = (seed + cycleNo) % 5;
    emit(317, 0, 0, id != 0);
    return {id};
  }
};
#define server localServer
#endif
#endif
