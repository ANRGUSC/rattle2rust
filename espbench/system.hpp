#ifdef CASE_ResetReason2
using esp_reset_reason_t = u;
enum {
  ESP_OK = 0,
  ESP_RST_UNKNOWN = 0,
  ESP_RST_POWERON,
  ESP_RST_EXT,
  ESP_RST_SW,
  ESP_RST_PANIC,
  ESP_RST_INT_WDT,
  ESP_RST_TASK_WDT,
  ESP_RST_WDT,
  ESP_RST_DEEPSLEEP,
  ESP_RST_BROWNOUT,
  ESP_RST_SDIO
};
u esp_reset_reason() { return emit(235, 0, 0, seed); }
u esp_task_wdt_add(void *) { return emit(237, 0, 0, seed % 2); }
void log_e(const char *) { emit(238); }
struct ResetConsole : Console {
  void printf(const char *, u r, const char *name) {
    const char *names[] = {"Unknown", "PowerOn",  "ExtPin",   "Reboot",
                           "Crash",   "WDT_Int",  "WDT_Task", "WDT_Other",
                           "Sleep",   "BrownOut", "SDIO",     ""};
    for (u i = 0; i < 12; i++)
      if (!strcmp(name, names[i])) {
        emit(236, r, i);
        return;
      }
    abort();
  }
  void printf(const char *, u t) { emit(239, t); }
} resetConsole;
#define Serial resetConsole
#endif
#ifdef CASE_GetMacAddress
using esp_mac_type_t = u;
enum {
  ESP_OK = 0,
  ESP_MAC_WIFI_STA,
  ESP_MAC_WIFI_SOFTAP,
  ESP_MAC_BT,
  ESP_MAC_ETH
};
String getDefaultMacAddress();
String getInterfaceMacAddress(u);
u esp_read_mac(byte *p, u i) {
  if (emit(242, i, 0, seed == i))
    return 1;
  for (u j = 0; j < 6; j++)
    p[j] = emit(243, j, 0, (seed * 67 + i * 11 + j) & 255);
  return 0;
}
u esp_efuse_mac_get_default(byte *p) { return esp_read_mac(p, 0); }
struct AddressConsole : Console {
  void print(const char *s) {
    const char *prefix[] = {"Wi-Fi Station", "WiFi Station", "WiFi Soft-AP",
                            "Bluetooth", "Ethernet"};
    for (u i = 0; i < 5; i++)
      if (!strncmp(prefix[i], s, strlen(prefix[i]))) {
        emit(241, i);
        return;
      }
    abort();
  }
  void println(const char *) { emit(240); }
  void println(String s) {
    if (s.empty()) {
      emit(245);
      return;
    }
    assert(s.size() == 17);
    for (u j = 0; j < 6; j++) {
      if (j)
        assert(s[j * 3 - 1] == ':');
      emit(244, j, std::stoul(s.substr(j * 3, 2), nullptr, 16));
    }
  }
} addrConsole;
#define Serial addrConsole
#endif
#ifdef CASE_SimpleBleDevice
#define CONFIG_BT_ENABLED 1
#define CONFIG_BLUEDROID_ENABLED 1
#define String(x) std::to_string(x)
u suffix(String s) {
  assert(s.find("BLE32 name: ") == 0);
  return std::stoul(s.substr(12));
}
struct SimpleBLE {
  void begin(const char *s) {
    assert(!strcmp(s, "ESP32 SimpleBLE"));
    emit(249);
  }
  void begin(String s) { emit(252, suffix(s)); }
};
struct {
  u getSdkVersion() { return emit(248, 0, 0, 321); }
} sdk;
#define ESP sdk
struct NameConsole : Console {
  u left = 0;
  void print(const char *) { emit(246); }
  void println(u v) { emit(247, v); }
  void println(const char *) { emit(250); }
  void println(String s) { emit(251, suffix(s)); }
  u available() { return emit(253, 0, 0, left); }
  u read() {
    assert(left);
    return emit(254, 0, 0, cycleNo + --left);
  }
} names;
#define Serial names
#endif
