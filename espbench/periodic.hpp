#if defined(CASE_BLE5_periodic_sync) || defined(CASE_BLE5_periodic_advertising)
#define CONFIG_BT_BLE_50_FEATURES_SUPPORTED 1
enum {
  BLE_ADDR_TYPE_RANDOM = 1,
  ESP_BLE_AD_TYPE_NAME_CMPL = 9,
  ESP_BLE_GAP_SET_EXT_ADV_PROP_NONCONN_NONSCANNABLE_UNDIRECTED = 0,
  ADV_CHNL_ALL = 7,
  ADV_FILTER_ALLOW_SCAN_ANY_CON_ANY = 0,
  EXT_ADV_TX_PWR_NO_PREFERENCE = 127,
  ESP_BLE_GAP_PHY_1M = 1,
  ESP_BLE_GAP_PHY_2M = 2
};
struct esp_ble_gap_ext_adv_params_t {
  u type, interval_min, interval_max, channel_map, own_addr_type,
      peer_addr_type;
  byte peer_addr[6];
  u filter_policy, tx_power, primary_phy, max_skip, secondary_phy, sid,
      scan_req_notif;
};
struct esp_ble_gap_periodic_adv_params_t {
  u interval_min, interval_max, properties;
};
struct BLEMultiAdvertising {
  BLEMultiAdvertising(u n) { assert(n == 1); }
  void setAdvertisingParams(u i, esp_ble_gap_ext_adv_params_t *p) {
    assert(!i && p->sid == 1 && p->secondary_phy == 2);
    emit(367, p->interval_min, p->interval_max);
  }
  void setAdvertisingData(u i, u n, byte *p) {
    assert(!i);
    for (u j = 0; j < n; j++)
      emit(368, j, p[j]);
  }
  void setInstanceAddress(u i, byte *p) {
    assert(!i);
    for (u j = 0; j < 6; j++)
      emit(369, j, p[j]);
  }
  void setDuration(u i, u d, u n) {
    assert(!i);
    emit(370, d, n);
  }
  void start() { emit(371); }
  void setPeriodicAdvertisingParams(u i, esp_ble_gap_periodic_adv_params_t *p) {
    assert(!i && !p->properties);
    emit(372, p->interval_min, p->interval_max);
  }
  void setPeriodicAdvertisingData(u i, u n, byte *p) {
    assert(!i);
    for (u j = 0; j < n; j++)
      emit(373, j, p[j]);
  }
  void startPeriodicAdvertising(u i) { emit(374, i); }
};
using esp_bd_addr_t = byte[6];
using esp_bt_status_t = u;
struct esp_ble_gap_periodic_adv_sync_params_t {
  u filter_policy, sid, addr_type;
  esp_bd_addr_t addr;
  u skip, sync_timeout;
};
byte *esp_ble_resolve_adv_data(byte *p, u type, byte *n) {
  assert(type == 9);
  *n = strlen((char *)p);
  emit(375, 0, 0,
       *n == 0 ? 0 : (!strcmp((char *)p, "ESP_MULTI_ADV_2M") ? 1 : 2));
  return *n ? p : nullptr;
}
void esp_ble_gap_periodic_adv_create_sync(
    esp_ble_gap_periodic_adv_sync_params_t *p) {
  assert(p->skip == 10 && p->sync_timeout == 1000);
  emit(376, p->sid, p->addr[0]);
}
void esp_ble_gap_stop_ext_scan() { emit(377); }
void log_i(const char *s) { emit(378, s[12]); }
void log_i(const char *, char *s) {
  assert(!strcmp(s, "ESP_MULTI_ADV_2M"));
  emit(379);
}
void log_i(const char *, u status) { emit(380, status); }
void log_i(const char *, u a, u b, u c, u d) {
  emit(381, a, b);
  emit(382, c, d);
}
struct PeriodicConsole : Console {
  void println(const char *s) { emit(383, *s); }
} periodicConsole;
#define Serial periodicConsole
#endif
