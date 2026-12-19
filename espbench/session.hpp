#ifdef CASE_FTM_Initiator
using SemaphoreHandle_t = bool *;
enum { FTM_STATUS_SUCCESS, ARDUINO_EVENT_WIFI_FTM_REPORT = 1, pdPASS = 1 };
constexpr u portMAX_DELAY = ~0u;
struct wifi_event_ftm_report_t {
  u status, dist_est, rtt_est;
  void *ftm_report_data;
};
struct arduino_event_t {
  struct {
    wifi_event_ftm_report_t wifi_ftm_report;
  } event_info;
};
bool ready;
bool *xSemaphoreCreateBinary() {
  ready = false;
  emit(466);
  return &ready;
}
void xSemaphoreGive(bool *p) {
  *p = true;
  emit(467);
}
u xSemaphoreTake(bool *p, u wait) {
  auto ok = *p;
  *p = false;
  return emit(468, wait, 0, ok);
}
struct Ftm : WifiStub {
  void (*cb)(arduino_event_t *);
  u count;
  void onEvent(decltype(cb) f, u id) {
    cb = f;
    attempts = count = 0;
    emit(469, id);
  }
  bool initiateFTM(u n, u period) {
    if (!emit(470, n, period, seed != 0))
      return false;
    arduino_event_t e{};
    auto &r = e.event_info.wifi_ftm_report;
    r.status = emit(471, 0, 0, count++ < seed ? 0 : seed);
    if (!r.status) {
      r.dist_est = emit(472, 0, 0, 150 + count * 100);
      r.rtt_est = emit(473, 0, 0, 1000 + count);
      r.ftm_report_data = malloc(1);
    }
    cb(&e);
    return true;
  }
} ftm;
#define WiFi ftm
struct FtmConsole : Console {
  void print(const char *s) { emit(474, *s); }
  void print(u n) { emit(475, n); }
  void println(const char *s) {
    const char *labels[] = {"Connecting to FTM Responder",
                            "UNSUPPORTED",
                            "CONF_REJECTED",
                            "NO_RESPONSE",
                            "FAIL",
                            "FTM Error: Initiate Session Failed",
                            "",
                            "WiFi Connected",
                            " ms"};
    for (u i = 0; i < 9; i++)
      if (!strcmp(s, labels[i])) {
        emit(476, i);
        return;
      }
    abort();
  }
  void printf(const char *, float m, u rtt) {
    emit(477, u(m * 100 + 0.5), rtt);
  }
} ftmLog;
#define Serial ftmLog
#endif
#ifdef CASE_WPS
enum {
  WPS_TYPE_PBC = 1,
  ESP_OK = 0,
  WIFI_MODE_STA = 1,
  ARDUINO_EVENT_WIFI_STA_START = 0,
  ARDUINO_EVENT_WIFI_STA_GOT_IP,
  ARDUINO_EVENT_WIFI_STA_DISCONNECTED,
  ARDUINO_EVENT_WPS_ER_SUCCESS,
  ARDUINO_EVENT_WPS_ER_FAILED,
  ARDUINO_EVENT_WPS_ER_TIMEOUT,
  ARDUINO_EVENT_WPS_ER_PIN
};
using esp_err_t = u;
using WiFiEvent_t = u;
#define CONFIG_IDF_TARGET "esp32c3"
struct esp_wps_config_t {
  u wps_type;
  struct {
    char manufacturer[32], model_number[32], model_name[32], device_name[32];
  } factory_info;
  char pin[9];
};
struct arduino_event_info_t {
  struct {
    byte pin_code[8];
  } wps_er_pin;
};
u esp_wifi_wps_enable(esp_wps_config_t *p) {
  return emit(478, p->wps_type, 0, seed == 1);
}
u esp_wifi_wps_start(u n) { return emit(479, n, 0, seed == 2); }
u esp_wifi_wps_disable() { return emit(480, 0, 0, seed == 3); }
const char *esp_err_to_name(u) { return "simulated failure"; }
struct Provision : WifiStub {
  void (*cb)(u, arduino_event_info_t);
  void onEvent(decltype(cb) f) {
    cb = f;
    emit(481);
  }
  void reconnect() { emit(482); }
  void begin() { emit(483); }
  String SSID() { return std::to_string(emit(484, 0, 0, seed + 12)); }
} provision;
#define WiFi provision
struct ProvisionConsole : Console {
  void println() { emit(7); }
  void println(u n) { emit(8, n); }
  void println(const char *s) {
    const char *labels[] = {
        "Starting WPS", "Station Mode Started",
        "Disconnected from station, attempting reconnection",
        "WPS Failed, retrying", "WPS Timedout, retrying"};
    for (u i = 0; i < 5; i++)
      if (!strcmp(labels[i], s)) {
        emit(485, i);
        return;
      }
    abort();
  }
  void println(String s) {
    if (s.find("WPS_PIN") == 0) {
      for (u i = 0; i < 8; i++)
        emit(486, i, s.at(10 + i));
    } else
      emit(487, s[0], std::stoul(s.substr(s.find_last_of(" :") + 1)));
  }
  void print(const char *s) { emit(488, *s); }
  void printf(const char *s, u e, const char *) { emit(489, s[4], e); }
} provisionLog;
#define Serial provisionLog
#endif
