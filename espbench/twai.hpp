#if defined(CASE_TWAItransmit) || defined(CASE_TWAIreceive)
using gpio_num_t = u;
struct twai_general_config_t {
  u tx, rx, mode;
};
using twai_timing_config_t = u;
using twai_filter_config_t = u;
enum {
  TWAI_MODE_NORMAL = 0,
  TWAI_MODE_LISTEN_ONLY = 1,
  ESP_OK = 0,
  TWAI_ALERT_TX_IDLE = 1,
  TWAI_ALERT_TX_SUCCESS = 2,
  TWAI_ALERT_TX_FAILED = 4,
  TWAI_ALERT_ERR_PASS = 8,
  TWAI_ALERT_BUS_ERROR = 16,
  TWAI_ALERT_RX_DATA = 32,
  TWAI_ALERT_RX_QUEUE_FULL = 64
};
#define TWAI_GENERAL_CONFIG_DEFAULT(a, b, c) {a, b, c}
#define TWAI_TIMING_CONFIG_500KBITS() 500
#define TWAI_FILTER_CONFIG_ACCEPT_ALL() 0
#define pdMS_TO_TICKS(x) (x)
struct twai_message_t {
  u identifier, data_length_code;
  byte data[8];
  bool rtr, extd;
};
struct twai_status_info_t {
  u bus_error_count, msgs_to_tx, tx_error_counter, tx_failed_count, msgs_to_rx,
      rx_missed_count, rx_overrun_count;
};
u twai_driver_install(twai_general_config_t *g, u *t, u *f) {
  assert(g->tx == 22 && g->rx == 21 && *f == 0);
  return emit(176, g->mode, *t, seed == 0);
}
u twai_start() { return emit(177, 0, 0, seed == 1); }
u twai_reconfigure_alerts(u alerts, void *) {
  return emit(178, alerts, 0, seed == 2);
}
static u frames;
void twai_read_alerts(u *p, u wait) {
  frames = cycleNo % 3;
  *p = emit(179, wait, 0, (cycleNo + 1) * 25);
}
void twai_get_status_info(twai_status_info_t *s) {
  *s = {emit(180, 0, 0, seed),    emit(180, 1, 0, cycleNo), emit(180, 2, 0, 3),
        emit(180, 3, 0, 2),       emit(180, 4, 0, frames),  emit(180, 5, 0, 1),
        emit(180, 6, 0, seed + 1)};
}
u twai_transmit(twai_message_t *p, u timeout) {
  assert(p->data_length_code == 4);
  for (u i = 0; i < 4; i++)
    emit(181, i, p->data[i]);
  return emit(182, p->identifier, timeout, cycleNo % 2);
}
u twai_receive(twai_message_t *p, u wait) {
  if (emit(183, wait, 0, frames == 0))
    return 1;
  --frames;
  p->extd = emit(184, 0, 0, frames == 1);
  p->rtr = emit(185, 0, 0, seed == 3);
  p->identifier = emit(186, 0, 0, 400 + cycleNo);
  p->data_length_code = emit(187, 0, 0, cycleNo + 2);
  for (u i = 0; i < p->data_length_code; i++)
    p->data[i] = emit(188, i, 0, 10 * i + seed);
  return 0;
}
void transmit_result(const char *s) { emit(189, *s == 'M' ? 1 : 0); }
#define printf(...) printf_replay(__VA_ARGS__)
void printf_replay(const char *s) { transmit_result(s); }
#endif
