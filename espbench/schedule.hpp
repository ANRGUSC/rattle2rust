int main() {
  u rounds = 5;
#ifdef CASE_eeprom_write
  rounds = 65;
#endif
#if defined(CASE_TickerBasic) || defined(CASE_TickerParameter) ||              \
    defined(CASE_Blinker)
  seed = 0;
  emit(0, 0);
  setup();
  for (cycleNo = 0; cycleNo < 125; cycleNo++) {
    emit(0, 1);
    loop();
#ifdef CASE_TickerBasic
    if (flipper.cb)
      flipper.fire();
#elif defined(CASE_TickerParameter)
    tickerSetLow.fire();
    tickerSetHigh.fire();
    tickerSetChar.fire();
#else
    if (cycleNo == 60)
      changer.fire();
    if (cycleNo % 10 == 0)
      toggler.fire();
    if (blinker.cb)
      blinker.fire();
#endif
  }
  return 0;
#endif
  for (seed = 0; seed < 5; seed++) {
    cycleNo = 0;
#ifdef CASE_WireMaster
    i = 0;
#endif
#ifdef CASE_WireSlave
    i = 0;
#endif
#ifdef CASE_GetChipID
    chipId = 0;
#endif
#ifdef CASE_eeprom_write
    addr = 0;
#endif
#ifdef CASE_RepeatTimer
    isrCounter = lastIsrAt = 0;
#endif
    emit(0, 0);
    setup();
    for (cycleNo = 0; cycleNo < rounds; cycleNo++) {
#ifdef CASE_AnalogReadContinuous
      if (cycleNo) {
        emit(0, 2);
        adc_callback();
      }
#endif
#ifdef CASE_RepeatTimer
      pins[0] = cycleNo != seed;
      if (hw.callback)
        for (u j = 0; j < cycleNo % 3; j++) {
          emit(0, 2);
          hw.callback();
        }
#endif
#ifdef CASE_WatchdogTimer
      presses = (cycleNo + seed) % 4;
#endif
      emit(0, 1);
      loop();
#ifdef CASE_WatchdogTimer
      if (cycleNo == rounds - 1) {
        emit(0, 2);
        hw.callback();
      }
#endif
#if defined(CASE_AsyncUDPClient) || defined(CASE_AsyncUDPServer) ||            \
    defined(CASE_AsyncUDPMulticastServer)
      if (udp.cb) {
        AsyncUDPPacket packet{};
        emit(0, 2, packet.length());
        for (u j = 0; j < packet.length(); j++)
          packet.payload[j] = emit(102, j, 0, (seed * 13 + j) & 255);
        udp.cb(packet);
      }
#endif
#ifdef CASE_WireSlave
      Wire.left = cycleNo * 4;
      emit(0, 2, Wire.left);
      Wire.receive(Wire.left);
      emit(0, 3);
      Wire.request();
#endif
    }
  }
}
