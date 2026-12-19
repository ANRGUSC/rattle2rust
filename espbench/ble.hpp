// Deterministic BLE device doubles. Connection events come from the schedule.
#define SOC_BLE_50_SUPPORTED 1
using String = std::string;
enum { ESP_GATT_PERM_READ = 1, ESP_BLE_GAP_SET_EXT_ADV_PROP_LEGACY = 16 };
struct BLE2901 {
  void setDescription(const char *d) {
    assert(!strcmp(d, "My own description for this characteristic."));
    emit(129);
  }
  void setAccessPermissions(u p) { emit(130, p); }
};
struct BLE2902 {};
struct BLECharacteristic;
struct BLEServer;
struct BLECharacteristicCallbacks {
  virtual void onWrite(BLECharacteristic *) = 0;
};
struct BLEServerCallbacks {
  virtual void onConnect(BLEServer *) = 0;
  virtual void onDisconnect(BLEServer *) = 0;
};
struct BLECharacteristic {
  enum {
    PROPERTY_READ = 1,
    PROPERTY_WRITE = 2,
    PROPERTY_NOTIFY = 4,
    PROPERTY_INDICATE = 8
  };
  BLECharacteristicCallbacks *cb = nullptr;
  void setCallbacks(BLECharacteristicCallbacks *f) {
    cb = f;
    emit(131);
  }
  void setValue(const char *text) {
    emit(132, !strcmp(text, "Hello World") ? 0 : 1);
  }
  void setValue(byte *p, u n) {
    u w = 0;
    assert(n == 1 || n == 4);
    memcpy(&w, p, n);
    emit(133, w, n);
  }
  void addDescriptor(BLE2901 *) { emit(134, 1); }
  void addDescriptor(BLE2902 *) { emit(134, 2); }
  void notify() { emit(135); }
  String getValue() {
    auto n = emit(136, 0, 0, cycleNo * 2);
    String s;
    for (u j = 0; j < n; j++)
      s += char(emit(137, j, 0, 65 + j + seed));
    return s;
  }
} writable, tx;
struct BLEService {
  BLECharacteristic *createCharacteristic(const char *uuid, u mask) {
    assert(strlen(uuid) == 36);
    emit(123, mask);
    return mask & 2 ? &writable : &tx;
  }
  void start() { emit(124); }
} service;
struct BLEAdvertising {
  void stop() { emit(363); }
  template <class T> void setAdvertisementData(T) { emit(364); }
  template <class T> void setScanResponseData(T) { emit(365); }
  void addServiceUUID(const char *id) {
    assert(strlen(id) == 36);
    emit(125);
  }
  void setScanResponse(bool v) { emit(126, v); }
  void setMinPreferred(u n) { emit(127, n); }
  void start() { emit(128); }
} adv;
struct BLEServer {
  BLEServerCallbacks *cb = nullptr;
  BLEService *createService(const char *id) {
    assert(strlen(id) == 36);
    emit(122);
    return &service;
  }
  void setCallbacks(BLEServerCallbacks *f) {
    cb = f;
    emit(138);
  }
  BLEAdvertising *getAdvertising() { return &adv; }
  void startAdvertising() { emit(139); }
} server;
struct BLEAdvertisedDevice {
  u i;
  String toString() { return std::to_string(i); }
};
struct esp_ble_gap_ext_adv_report_t {
  u event_type, adv_data_len, data_status;
  byte adv_data[32];
  u sid;
  byte addr[6];
};
struct BLEAdvertisedDeviceCallbacks {
  virtual void onResult(BLEAdvertisedDevice) = 0;
};
struct BLEExtAdvertisingCallbacks {
  virtual void onResult(esp_ble_gap_ext_adv_report_t) = 0;
};
struct BLEScanResults {
  u count;
  u getCount() { return emit(140, 0, 0, count); }
};
struct esp_ble_periodic_adv_sync_estab_param_t {
  u status, sync_handle, sid, period_adv_interval, adv_phy;
};
struct esp_ble_gap_periodic_adv_report_t {
  u sync_handle, data_status, data_length, rssi;
};
struct BLEPeriodicScanCallbacks {
  virtual void onStop(u) = 0;
  virtual void onLostSync(uint16_t) = 0;
  virtual void onSync(esp_ble_periodic_adv_sync_estab_param_t) = 0;
  virtual void onReport(esp_ble_gap_periodic_adv_report_t) = 0;
};
struct BLEScan {
  BLEPeriodicScanCallbacks *periodic;
  void setPeriodicScanCallback(BLEPeriodicScanCallbacks *f) {
    periodic = f;
    emit(384);
  }
  BLEAdvertisedDeviceCallbacks *cb;
  BLEExtAdvertisingCallbacks *ext;
  BLEScanResults results;
  void setAdvertisedDeviceCallbacks(BLEAdvertisedDeviceCallbacks *f) {
    cb = f;
    emit(141);
  }
  void setExtendedScanCallback(BLEExtAdvertisingCallbacks *f) {
    ext = f;
    emit(142);
  }
  void setExtScanParams() { emit(143); }
  void startExtScan(u n, u d) { emit(144, n, d); }
  void setActiveScan(bool active) { emit(145, active); }
  void setInterval(u n) { emit(146, n); }
  void setWindow(u n) { emit(147, n); }
  BLEScanResults *start(u n, bool repeat) {
    results.count = emit(148, n, repeat, (seed + cycleNo) % 5);
    for (u j = 0; j < results.count; j++)
      cb->onResult({emit(149, j, 0, 1000 + j + seed)});
    return &results;
  }
  void clearResults() { emit(150); }
} scanner;
struct BLEDevice {
  static void setPower(u v) { emit(366, v); }
  static void init(const char *name) {
    const char *names[] = {"",         "Long name works now", "ESP32",
                           "MyESP32",  "UART Service",        "URLBeacon",
                           "TLMBeacon"};
    for (u n = 0; n < 7; n++)
      if (!strcmp(name, names[n])) {
        emit(121, n);
        return;
      }
    abort();
  }
  static BLEServer *createServer() {
    emit(151);
    return &server;
  }
  static BLEAdvertising *getAdvertising() { return &adv; }
  static void startAdvertising() { adv.start(); }
  static BLEScan *getScan() {
    emit(152);
    return &scanner;
  }
};
