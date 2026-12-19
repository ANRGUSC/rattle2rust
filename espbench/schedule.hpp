int main() {
#if defined(CASE_Mutex) || defined(CASE_Semaphore)
  emit(0, 0);
  setup();
  for (cycleNo = 0; cycleNo < 12; cycleNo++) {
    emit(0, 1);
    loop();
#ifdef CASE_Mutex
    resume_worker(cycleNo % 2);
    resume_worker(1 - cycleNo % 2);
#else
    for (u j = 0; j < 3; j++)
      resume_worker(5 + j);
    for (u j = 0; j < 5; j++)
      resume_worker((j + cycleNo) % 5);
#endif
  }
  return 0;
#endif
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
  u scenarios = 5;
#ifdef CASE_ResetReason2
  scenarios = 12;
#endif
#ifdef CASE_SimpleBleDevice
  scenarios = 1;
  rounds = 25;
#endif
  for (seed = 0; seed < scenarios; seed++) {
    cycleNo = 0;
#ifdef CASE_WiFiClientConnect
    attempts = 0;
#endif
#ifdef CASE_WiFiMultiAdvanced
    if (seed)
      break;
#endif
#if defined(CASE_TWAItransmit) || defined(CASE_TWAIreceive)
    driver_installed = false;
#endif
#ifdef CASE_TWAItransmit
    ticks = 0;
    previousMillis = 0;
#endif
#ifdef CASE_Simple_tone
    count = 0;
    sample = 500;
    rounds = 64;
#endif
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
#if defined(CASE_Server_multiconnect) || defined(CASE_Notify) ||               \
    defined(CASE_UART)
    deviceConnected = oldDeviceConnected = false;
#ifdef CASE_UART
    txValue = 0;
#else
    value = 0;
#endif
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
#ifdef CASE_SimpleBleDevice
      pins[0] = (cycleNo % 4) < 2;
      names.left = cycleNo % 3;
      ticks += 600;
#endif
#ifdef CASE_WatchdogTimer
      presses = (cycleNo + seed) % 4;
#endif
#if defined(CASE_Server_multiconnect) || defined(CASE_Notify) ||               \
    defined(CASE_UART)
      if (cycleNo == 1 || cycleNo == 4) {
        emit(0, 2);
        server.cb->onConnect(&server);
      }
      if (cycleNo == 3) {
        emit(0, 3);
        server.cb->onDisconnect(&server);
      }
#endif
#if defined(CASE_Write) || defined(CASE_UART)
      emit(0, 4);
      writable.cb->onWrite(&writable);
#endif
#ifdef CASE_BLE5_extended_scan
      emit(0, 2, cycleNo % 2);
      auto n = emit(157, 0, 0, seed + cycleNo);
      auto status = emit(158, 0, 0, cycleNo % 3);
      scanner.ext->onResult({(cycleNo % 2) * 16, n, status});
#endif
#ifdef CASE_TWAItransmit
      ticks += 700;
#endif
#ifdef ETHERNET_CASE
      if (!cycleNo)
        Network.dispatch(0);
      Network.dispatch(cycleNo + 1);
#endif
#ifdef CASE_WiFiUDPClient
      ticks += 1000;
      if (cycleNo == 1 || cycleNo == 4) {
        emit(0, 2, cycleNo == 4);
        WiFi.event(cycleNo == 4);
      }
#endif
#ifdef CASE_WiFiClientConnect
      pins[0] = cycleNo % 2;
#endif
#ifdef CASE_WiFiMultiAdvanced
      emit(0, 2);
      emit(234, wifiMulti.check());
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
