#include <functional>
using String = std::string;
#define F(x) x
enum {
  HTTP_GET,
  HTTP_POST,
  HTTP_PUT,
  RAW_START = 0,
  RAW_WRITE,
  RAW_END,
  UPLOAD_FILE_START = 0,
  UPLOAD_FILE_WRITE,
  UPLOAD_FILE_END,
  FILE_WRITE = 1
};
struct UriBraces {
  UriBraces(const char *) {}
};
struct UriRegex {
  UriRegex(const char *) {}
};
struct Link {
  u id;
  bool hasIP() { return emit(655, id, 0, cycleNo != 4); }
  u localIP() { return id; }
};
struct WebRadio : WifiStub {
  Link STA{1}, AP{2};
  bool softAP(const char *, const char *pw = nullptr) {
    return emit(656, pw != nullptr, 0, 1);
  }
  u softAPIP() { return emit(657, 0, 0, 0xc0a80401); }
} wifi;
#define WiFi wifi
struct {
  bool begin(const char *s) { return emit(658, *s, 0, seed == 0); }
  void addService(const char *, const char *, u p) { emit(659, p); }
} MDNS;
struct WebLog : Console {
  void println() { emit(7); }
  void println(u v) { emit(8, v); }
  void println(const char *s) {
    const char *msgs[] = {"",
                          "........",
                          "MDNS responder started",
                          "HTTP server started",
                          "Multi-homed Servers example starting",
                          "HTTP server0 started",
                          "HTTP server1 started",
                          "HTTP server2 started",
                          ":8081",
                          "SD Card initialized.",
                          "**********",
                          "Booting Sketch...",
                          "Authentication fail!",
                          "WiFi Failed"};
    for (u j = 0; j < 14; j++)
      if (!strcmp(s, msgs[j])) {
        emit(660, j);
        return;
      }
    abort();
  }
  void println(String s) {
    assert(s[0] == '/');
    emit(661, std::stoul(s.substr(1)));
  }
  void print(u v) { emit(57, v); }
  void print(const char *s) { emit(662, *s, strlen(s)); }
  void printf(const char *) { emit(663); }
  void printf(const char *f, const char *s) { emit(664, *f, *s); }
  void printf(const char *, const char *, const char *) { emit(665); }
  void printf(const char *, u n) { emit(666, n); }
} webLog;
#define Serial webLog
struct HTTPUpload {
  u status, currentSize, totalSize;
  byte buf[16];
  String filename;
};
using HTTPRaw = HTTPUpload;
using Callback = std::function<void()>;
struct WebServer {
  u id = 0, port, addr = 0;
  WebServer(u p) : port(p) {}
  WebServer(u a, u p) : id(a == 0xc0a80401 ? 2 : 1), port(p), addr(a) {}
  Callback handlers[5], missing, process, finish;
  u count = 0;
  bool (*filters[2])(WebServer &){};
  WebServer &on(const char *path, Callback f) {
    emit(667, id, !strcmp(path, "/inline"));
    handlers[count++] = f;
    return *this;
  }
  void on(UriBraces, Callback f) {
    emit(667, id, 2);
    handlers[count++] = f;
  }
  void on(UriRegex, Callback f) {
    emit(667, id, 3);
    handlers[count++] = f;
  }
  void on(UriRegex, u method, Callback a, Callback b) {
    emit(668, method);
    finish = a;
    process = b;
  }
  void on(const char *path, u method, Callback f) {
    assert(method == HTTP_GET);
    on(path, f);
  }
  void on(const char *, u method, Callback a, Callback b) {
    emit(668, method);
    finish = a;
    process = b;
  }
  void setFilter(bool (*f)(WebServer &)) {
    filters[count - 1] = f;
    emit(669, count - 1);
  }
  void onNotFound(Callback f) {
    missing = f;
    emit(670, id);
  }
  void begin() { emit(671, addr, port); }
  struct Client {
    u localIP() { return emit(672, 0, 0, cycleNo % 2 + 1); }
  };
  Client client() { return {}; }
  String uri() {
    emit(673);
    return "/missing";
  }
  u method() { return emit(674, 0, 0, cycleNo % 2); }
  int args() { return emit(675, 0, 0, cycleNo % 3); }
  String argName(u i) { return "arg" + std::to_string(i); }
  String arg(u i) { return std::to_string(emit(687, i, 0, i + 7)); }
  String pathArg(u i) { return std::to_string(emit(676, i, 0, i + 11)); }
  void send(u code, const char *mime, String msg) {
    u tag = 0;
    if (code == 404) {
      assert(msg.find("File Not Found") == 0);
      for (u j = 0; j < cycleNo % 3; j++) {
        assert(msg.find(" " + argName(j) + ": " + std::to_string(j + 7) +
                        "\n") != String::npos);
        emit(686, j, j + 7);
      }
      tag = 4;
    } else if (msg == "hello from esp32!")
      tag = 1;
    else if (msg == "this works as well")
      tag = 2;
    else if (msg.find("STA clients") != String::npos)
      tag = 5;
    else if (msg.find("AP clients") != String::npos)
      tag = 6;
    else if (msg.find("Hello from server") == 0)
      tag = 10 + id;
    else if (msg.find("User: ") == 0) {
      tag = 7;
      emit(677, std::stoul(msg.substr(7)),
           msg.find("Device") != String::npos
               ? std::stoul(msg.substr(msg.rfind(" '") + 2))
               : 0);
    } else if (msg == "FAIL")
      tag = 8;
    else if (msg == "Success! Rebooting...")
      tag = 9;
    else if (!strcmp(mime, "text/html"))
      tag = 3;
    else
      assert(msg.empty());
    emit(678, code, tag);
  }
  void collectHeaders(const char **, u n) { emit(679, n); }
  bool authenticate(const char *, const char *) {
    return emit(680, 0, 0, cycleNo != 0 && cycleNo != 2);
  }
  void requestAuthentication() { emit(681); }
  void sendHeader(const char *k, const char *v) {
    assert(!strcmp(k, "Connection") && !strcmp(v, "close"));
    emit(682);
  }
  String header(String k) {
    bool origin = k == "Origin";
    u h = emit(683, origin, 0, origin && cycleNo == 6 ? 2 : 1);
    return (origin ? "http://" : "") + std::to_string(h);
  }
  HTTPUpload chunk;
  HTTPUpload &upload() {
    emit(684, 0, 0, chunk.status);
    if (chunk.status)
      emit(694, 0, 0, chunk.status == 1 ? chunk.currentSize : chunk.totalSize);
    return chunk;
  }
  HTTPRaw &raw() { return upload(); }
  void handleClient() {
#ifdef FILTERS
    auto route = emit(685, id, 0, cycleNo == 4 ? 0 : cycleNo % 3);
    if (route == 0) {
      if (filters[0](*this))
        handlers[0]();
      else if (filters[1](*this))
        handlers[1]();
      else
        missing();
    } else if (route == 1)
      handlers[2]();
    else
      missing();
#elif defined(FILE_TRANSFER) || defined(UPDATE_TRANSFER)
#ifdef FILE_TRANSFER
    u part = cycleNo % 5;
#else
    u part = cycleNo < 2 ? 4 : (cycleNo - 2) % 4;
#endif
    emit(685, id, 0, part);
    if (part < 3) {
      chunk = {part, 8, 8, {1, 2, 3, 4, 5, 6, 7, 8}, "firmware"};
      process();
    } else if (part == 3)
      finish();
    else if (missing)
      missing();
    else
      handlers[0]();
#else
    u route = emit(685, id, 0, (cycleNo + id) % (count + 1));
    if (route < count)
      handlers[route]();
    else if (missing)
      missing();
#endif
  }
};
