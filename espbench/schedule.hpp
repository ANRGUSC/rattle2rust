int main() {
#if defined(CASE_EddystoneTLM_Beacon) || defined(CASE_EddystoneURL_Beacon)
  for (cycleNo = 0; cycleNo < 5; cycleNo++) {
    emit(0, cycleNo ? 2 : 0);
    setup();
  }
  return 0;
#endif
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
#ifdef CASE_ESP_NOW_Broadcast_Slave
  scenarios = 1;
  rounds = 12;
#endif
#ifdef CASE_WiFiBlueToothSwitch
  scenarios = 1;
  rounds = 34;
#endif
#ifdef CASE_Record_to_WAV
  scenarios = 6;
#endif
#if defined(CASE_WiFiExtender) || defined(CASE_ETH_WIFI_BRIDGE)
  rounds = 12;
#endif
#ifdef CASE_WPS
  rounds = 7;
#endif
  for (seed = 0; seed < scenarios; seed++) {
    cycleNo = 0;
#ifdef CASE_WiFiTelnetToSerial
    serverClients[0] = {};
#endif
#ifdef CASE_WiFiClientEnterprise
    counter = 0;
#endif
#if defined(CASE_mDNS_Web_Server) || defined(CASE_mDNS_SD_Extended)
    attempts = 0;
#endif
#ifdef CASE_BLE5_periodic_sync
    periodic_sync = false;
#endif
#ifdef CASE_iBeacon
    deviceConnected = false;
    value = 0;
#endif
#ifdef CASE_WiFiIPv6
    wifi_connected = false;
#endif
#ifdef CASE_ESP_NOW_Broadcast_Master
    msg_count = 0;
#endif
#if defined(CASE_SimpleWiFiServer) || defined(CASE_WiFiClientConnect)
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
#if defined(CASE_iBeacon) || defined(CASE_Server_multiconnect) ||              \
    defined(CASE_Notify) || defined(CASE_UART)
#ifndef CASE_iBeacon
    deviceConnected = oldDeviceConnected = false;
#endif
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
#if defined(CASE_iBeacon) || defined(CASE_Server_multiconnect) ||              \
    defined(CASE_Notify) || defined(CASE_UART)
      if (cycleNo == 1 || cycleNo == 4) {
        emit(0, 2);
        server.cb->onConnect(&server);
      }
      if (cycleNo == 3) {
        emit(0, 3);
        server.cb->onDisconnect(&server);
      }
#endif
#if defined(CASE_iBeacon) || defined(CASE_Write) || defined(CASE_UART)
      emit(0, 4);
      writable.cb->onWrite(&writable);
#endif
#ifdef CASE_BLE5_periodic_sync
      {
        esp_ble_gap_ext_adv_report_t r{};
        strcpy((char *)r.adv_data,
               cycleNo == 0 ? (seed ? "other" : "") : "ESP_MULTI_ADV_2M");
        r.sid = seed + 1;
        r.addr[0] = seed + 33;
        emit(0, 2, r.sid);
        emit(385, 0, 0, r.addr[0]);
        scanner.ext->onResult(r);
        if (cycleNo == 1) {
          emit(0, 3, r.sid);
          auto status = emit(386, 0, 0, 0);
          auto handle = emit(387, 0, 0, 42 + seed);
          auto period = emit(388, 0, 0, 800 + seed);
          auto phy = emit(389, 0, 0, 2);
          scanner.periodic->onSync({status, handle, r.sid, period, phy});
        }
        if (cycleNo == 2) {
          emit(0, 4, 42 + seed);
          auto status = emit(390, 0, 0, seed % 3);
          auto size = emit(391, 0, 0, seed + 12);
          auto rssi = emit(392, 0, 0, 0u - 55 - seed);
          scanner.periodic->onReport({42 + seed, status, size, rssi});
        }
        if (cycleNo == 3) {
          emit(0, 5);
          scanner.periodic->onLostSync(42 + seed);
          emit(0, 6);
          scanner.periodic->onStop(0);
        }
      }
#endif
#ifdef CASE_BLE5_extended_scan
      emit(0, 2, cycleNo % 2);
      auto n = emit(157, 0, 0, seed + cycleNo);
      auto status = emit(158, 0, 0, cycleNo % 3);
      scanner.ext->onResult({(cycleNo % 2) * 16, n, status});
#endif
#ifdef CASE_ESP_NOW_Serial
      NowSerial.rx = (seed + cycleNo) % 4;
      NowSerial.tx = cycleNo % 4;
      nowConsole.left = seed;
#endif
#ifdef CASE_ESP_NOW_Broadcast_Slave
      ticks += 3000;
      if (cycleNo < 5) {
        esp_now_recv_info_t info{};
        info.src_addr[0] = cycleNo + 1;
        if (cycleNo)
          memset(info.des_addr, 255, 6);
        emit(0, 2, info.src_addr[0]);
        emit(302, 0, 0, cycleNo != 0);
        ESP_NOW.cb(&info, nullptr, 0, nullptr);
      }
      if (!masters.empty()) {
        u idx = cycleNo % masters.size();
        emit(0, 3, idx);
        auto b = emit(303, 0, 0, cycleNo % 2);
        auto seq = emit(304, 0, 0, cycleNo + 47);
        auto payload = "Hello, World! #" + std::to_string(seq);
        masters[idx]->onReceive((const byte *)payload.c_str(),
                                payload.size() + 1, b);
      }
#endif
#ifdef CASE_TWAItransmit
      ticks += 700;
#endif
#if defined(CASE_WiFiExtender) || defined(CASE_ETH_WIFI_BRIDGE)
      if (seed) {
        const u order[] = {6, 0, 1, 2, 7, 9, 10, 8, 3, 4, 5, 11};
        u status = order[cycleNo];
        emit(0, 2, status);
        arduino_event_info_t info{};
        if (status == 9)
          info.wifi_ap_staipassigned.ip.addr =
              emit(427, 0, 0, 0xc0a80402 + seed);
        Network.cb(status, info);
      }
#endif
#ifdef ETHERNET_CASE
      if (!cycleNo)
        Network.dispatch(0);
      Network.dispatch(cycleNo + 1);
#endif
#ifdef CASE_WiFiBlueToothSwitch
      pins[0] = (cycleNo % 4) < 2;
      emit(0, 2, cycleNo % 8);
      WiFi.event(cycleNo % 8);
#endif
#ifdef CASE_WiFiIPv6
      Serial.left = cycleNo;
      if (!cycleNo)
        for (u status : {0, 2, 3, 4, 8}) {
          emit(0, 2, status);
          WiFi.event(status);
        }
      if (cycleNo == 1 || cycleNo == 3 || cycleNo == 4) {
        u status = cycleNo == 3 ? 6 : 5;
        emit(0, 2, status);
        WiFi.event(status);
      }
#endif
#ifdef CASE_WPS
      const u steps[] = {0, 4, 5, 6, 3, 1, 2};
      auto status = steps[cycleNo];
      emit(0, 2, status);
      arduino_event_info_t info{};
      if (status == 6)
        for (u i = 0; i < 8; i++)
          info.wps_er_pin.pin_code[i] = emit(490, i, 0, 'A' + i);
      WiFi.cb(status, info);
#endif
#ifdef CASE_WiFiTelnetToSerial
      Serial1.left = seed + cycleNo;
#endif
#ifdef CASE_WiFiClientEnterprise
      if (cycleNo == 2)
        WiFi.wait = 4;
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
#ifdef CASE_ESP_NOW_Broadcast_Slave
  for (auto p : masters)
    delete p;
#endif
}
