#if defined(CASE_BasicHttpsClient) || defined(CASE_BasicHttpClient) ||         \
    defined(CASE_StreamHttpClient) || defined(CASE_ReuseConnection) ||         \
    defined(CASE_WiFiMultiAdvanced)
enum { HTTP_CODE_OK = 200, HTTP_CODE_MOVED_PERMANENTLY = 301 };
struct NetworkClient {
  u left = 0;
  u available() { return emit(205, 0, 0, left); }
  u readBytes(byte *buf, u count) {
    assert(count <= left);
    emit(206, count);
    for (u j = 0; j < count; j++)
      buf[j] = emit(207, j, 0, (left + j) & 255);
    left -= count;
    return count;
  }
};
struct HTTPClient {
  NetworkClient stream;
  void begin(const char *url) {
    assert(!strncmp(url, "http", 4));
    emit(208);
  }
  void setReuse(bool b) { emit(209, b); }
  int GET() {
    stream.left = seed ? 130 : 7;
    int codes[] = {200, -1, 200, 301, 404};
    return int(emit(210, 0, 0, codes[cycleNo % 5]));
  }
  void end() { emit(211); }
  void writeToStream(Console *c) {
    assert(c == &Serial);
    emit(212);
  }
  String getString() { return std::to_string(emit(213, 0, 0, seed + 11)); }
  String errorToString(int code) {
    return std::to_string(emit(214, code, 0, 33));
  }
  int getSize() { return int(emit(215, 0, 0, seed > 1 ? ~0u : stream.left)); }
  NetworkClient *getStreamPtr() { return &stream; }
  bool connected() { return emit(216, 0, 0, stream.left > 0); }
};
#endif
#ifdef CASE_WiFiUDPClient
using boolean = bool;
using WiFiEvent_t = u;
enum { ARDUINO_EVENT_WIFI_STA_GOT_IP, ARDUINO_EVENT_WIFI_STA_DISCONNECTED };
void WiFiEvent(u);
void connectToWiFi(const char *, const char *);
struct NetworkUDP {
  void begin(u ip, u port) { emit(228, ip, port); }
  void beginPacket(const char *ip, u port) {
    assert(!strcmp(ip, "192.168.0.255"));
    emit(229, port);
  }
  void printf(const char *f, u n) {
    assert(!strcmp(f, "Seconds since boot: %lu"));
    emit(230, n);
  }
  void endPacket() { emit(231); }
};
#endif
#ifdef CASE_WiFiClientConnect
enum {
  WL_NO_SSID_AVAIL = 1,
  WL_SCAN_COMPLETED = 2,
  WL_CONNECT_FAILED = 4,
  WL_CONNECTION_LOST = 5,
  WL_DISCONNECTED = 6,
  INPUT = 1
};
#endif
