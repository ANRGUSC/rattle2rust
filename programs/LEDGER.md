# Evidence for the second hundred

Rows follow the [frozen manifest](frozen.json). The original C3 column refers to the upstream Arduino build. Calls count entries into virtual services under the responsive profile. Text reached combines three dynamic profiles and excludes the harness. The [AOT column](aot/) counts statically checked guest PCs in both linked RV32IM and RV32IMC translations, including harness and virtual services.

The [typed translation](ssa/) starts from LLVM before instruction selection. Its columns give the number of basic blocks checked symbolically and the four paired C3 profiles. The partial trace at 73 has a separate [RV32IM setup proof](ssa/RetryCase.lean) for arbitrarily many retries. These counts are separate from direct events, AOT PCs and the three earlier image profiles.

Direct events compare the C++ host fixture with handwritten or source-translated Rattle ([storage](storage/), [RMT](pulses/)). Table sizes count checked cells. [All replies](straight/) quantifies over 32-bit service replies. Boot covers legal wake histories. [FIFO](rtos/) includes a stall theorem and 2,050 paired runs. In the last column yes denotes the [symbolic study](finite/), Lean denotes additional [interactive pairs](io/). Ten symbolic pairs also have interactive proofs. Index 9 is the empty template. A dash means evidence is missing. All 100 lack unrestricted source equivalence and physical measurements.

| # | Split | Sketch | Original C3 | Matched profiles | Calls | Text reached | AOT PCs | Typed blocks | Typed C3 | Direct events | Lean result | Direct RV32 pair |
|---:|---|---|---|---:|---:|---:|---:|---:|---|---:|---|---|
| 1 | dev | WebServer | default | 3 | 52 | 407/1685 | 2223 | 127 | 4 | — | — | — |
| 2 | dev | CIBoardsTest | default | 3 | 33 | 105/121 | 278 | 6 | 4 | 8200 | table 2050 + interactions | yes |
| 3 | dev | RMT_EndOfTransmissionState | default | 3 | 11 | 95/95 | 198 | 6 | 4 | 56 | interactions | Lean |
| 4 | dev | MinimalDiagnostics | default | 3 | 13 | 95/103 | 218 | 6 | 4 | 40 | table 18 + interactions | yes |
| 5 | dev | Client | default | 3 | 20 | 117/710 | 1078 | 59 | 4 | — | — | — |
| 6 | dev | TouchButtonV2 | build failed | 3 | 7 | 54/90 | 175 | 8 | 4 | 72 | table 35 + interactions | yes |
| 7 | dev | SPIFFS_Test | default | 3 | 37 | 420/753 | 948 | 56 | 4 | 21 | table 8 | — |
| 8 | dev | ESP_NOW_Network | default | 3 | 33 | 258/1214 | 1443 | 120 | 4 | — | — | — |
| 9 | dev | ExampleTemplate | empty | 3 | 0 | 2/2 | 57 | 2 | 4 | 6 | interactions | Lean |
| 10 | dev | PPP_WIFI_BRIDGE | default | 3 | 24 | 195/617 | 914 | 34 | 4 | — | — | — |
| 11 | dev | SDMMC_time | build failed | 3 | 20 | 167/804 | 1063 | 52 | 4 | 21 | table 8 | — |
| 12 | dev | Zigbee_Thermostat | build failed | 3 | 40 | 286/454 | 702 | 32 | 4 | — | — | — |
| 13 | dev | ConsumerControl | empty | 3 | 6 | 48/48 | 145 | 5 | 4 | 40 | table 9 + interactions | yes |
| 14 | dev | RMakerSwitch | large | 3 | 24 | 164/328 | 579 | 22 | 4 | — | — | — |
| 15 | dev | hello_world | default | 3 | 36 | 226/351 | 533 | 48 | 4 | — | — | — |
| 16 | dev | ResetReason | default | 3 | 15 | 104/227 | 319 | 36 | 4 | 1089 | interactions | Lean |
| 17 | dev | bt_remove_paired_devices | build failed | 3 | 11 | 93/199 | 359 | 15 | 4 | — | — | — |
| 18 | dev | LEDCGammaFade | build failed | 3 | 14 | 115/187 | 284 | 8 | 4 | 794 | interactions | Lean |
| 19 | dev | WiFiClient | default | 3 | 124 | 344/381 | 608 | 17 | 4 | — | — | — |
| 20 | dev | LITTLEFS_time | default | 3 | 70 | 502/818 | 1065 | 45 | 4 | 21 | table 8 | — |
| 21 | dev | Authorization | default | 3 | 23 | 94/164 | 342 | 11 | 4 | — | — | — |
| 22 | dev | AWS_S3_OTA_Update | default | 3 | 53 | 383/791 | 1103 | 41 | 4 | — | — | — |
| 23 | dev | Queue | default | 3 | 7 | 73/164 | 285 | 21 | 4 | 166 | FIFO | yes |
| 24 | dev | HEXBuilder | default | 3 | 26 | 166/187 | 323 | 19 | 4 | — | — | — |
| 25 | dev | SD_time | default | 3 | 20 | 153/790 | 1049 | 52 | 4 | 21 | table 8 | — |
| 26 | dev | SimpleNode | build failed | 3 | 12 | 52/52 | 155 | 2 | 4 | 40 | table 12 + all replies + interactions | yes |
| 27 | dev | MatterSmartButon | large | 3 | 23 | 215/278 | 464 | 20 | 4 | — | — | — |
| 28 | dev | Basic | build failed | 3 | 12 | 93/182 | 315 | 16 | 4 | 169 | interactions | Lean |
| 29 | dev | CameraWebServer | build failed | 3 | 10 | 181/205 | 371 | 14 | 4 | — | — | — |
| 30 | dev | onReceiveExample | default | 3 | 9 | 103/181 | 335 | 17 | 4 | — | — | — |
| 31 | dev | SimpleAuthentification | default | 3 | 30 | 242/1073 | 1397 | 58 | 4 | — | — | — |
| 32 | dev | RMT_LED_Blink | default | 3 | 176 | 450/500 | 609 | 56 | 4 | 56 | interactions | Lean |
| 33 | dev | DiagnosticsSmokeTest | default | 3 | 14 | 132/192 | 352 | 16 | 4 | — | — | — |
| 34 | dev | BLE5_multi_advertising | default | 3 | 28 | 173/174 | 316 | 3 | 4 | — | — | — |
| 35 | dev | TouchButton | build failed | 3 | 11 | 63/87 | 184 | 7 | 4 | 84 | table 35 + interactions | yes |
| 36 | dev | SPIFFS_time | default | 3 | 43 | 426/742 | 989 | 46 | 4 | 21 | table 8 | — |
| 37 | dev | PPP_Basic | default | 3 | 62 | 336/463 | 750 | 37 | 4 | — | — | — |
| 38 | dev | SD2USBMSC | build failed | 3 | 28 | 185/325 | 518 | 26 | 4 | — | — | — |
| 39 | dev | Zigbee_Color_Dimmable_Light | build failed | 3 | 15 | 137/292 | 510 | 24 | 4 | — | — | — |
| 40 | dev | USBVendor | empty | 3 | 16 | 124/414 | 619 | 36 | 4 | — | — | — |
| 41 | dev | RMakerSonoffDualR3 | large | 3 | 45 | 282/582 | 839 | 38 | 4 | — | — | — |
| 42 | dev | SerialToSerialBT_SSP | build failed | 3 | 14 | 163/473 | 717 | 107 | 4 | — | — | — |
| 43 | dev | WiFiClientEvents | default | 3 | 14 | 127/380 | 525 | 47 | 4 | — | — | — |
| 44 | dev | LITTLEFS_test | default | 3 | 74 | 634/1055 | 1292 | 74 | 4 | 21 | table 8 | — |
| 45 | dev | HTTPClientEnterprise | default | 3 | 52 | 212/274 | 495 | 18 | 4 | — | — | — |
| 46 | dev | SD_Update | default | 3 | 8 | 73/366 | 584 | 35 | 4 | — | — | — |
| 47 | dev | BasicMultiThreading | default | 3 | 4 | 64/127 | 242 | 10 | 4 | — | — | — |
| 48 | dev | MD5Builder | default | 3 | 45 | 219/233 | 381 | 5 | 4 | — | — | — |
| 49 | dev | SD_Test | default | 3 | 4 | 54/848 | 1079 | 60 | 4 | 21 | table 8 | — |
| 50 | dev | SimpleCLI | build failed | 3 | 5 | 42/42 | 127 | 2 | 4 | 40 | table 4 + all replies + interactions | yes |
| 51 | dev | MatterMinimum | large | 3 | 22 | 249/280 | 466 | 27 | 4 | — | — | — |
| 52 | dev | OnReceiveError_BREAK_Demo | default | 3 | 763 | 320/367 | 546 | 45 | 4 | — | — | — |
| 53 | dev | HttpBasicAuthSHA1orBearerToken | default | 3 | 25 | 184/486 | 781 | 42 | 4 | — | — | — |
| 54 | dev | RMTCallback | default | 3 | 11 | 127/164 | 261 | 14 | 4 | — | — | — |
| 55 | dev | Beacon_Scanner | default | 3 | 25 | 110/548 | 899 | 27 | 4 | — | — | — |
| 56 | dev | TouchRead | build failed | 3 | 9 | 44/44 | 129 | 2 | 4 | 12 | table 14 + all replies + interactions | yes |
| 57 | dev | SDMMC_Test | build failed | 3 | 6 | 54/832 | 1069 | 57 | 4 | 21 | table 8 | — |
| 58 | dev | Zigbee_On_Off_Light | build failed | 3 | 16 | 136/204 | 386 | 17 | 4 | — | — | — |
| 59 | dev | CompositeDevice | empty | 3 | 37 | 225/633 | 994 | 55 | 4 | — | — | — |
| 60 | dev | RMakerCustomAirCooler | large | 3 | 48 | 291/569 | 868 | 33 | 4 | — | — | — |
| 61 | dev | SerialToSerialBT | build failed | 3 | 15 | 99/113 | 264 | 7 | 4 | 8200 | table 2050 + interactions | yes |
| 62 | dev | OTAWebUpdater | default | 3 | 64 | 365/911 | 1266 | 86 | 4 | — | — | — |
| 63 | dev | SHA1Builder | default | 3 | 45 | 219/233 | 381 | 5 | 4 | — | — | — |
| 64 | dev | ExtendedRouterNode | build failed | 3 | 29 | 190/216 | 357 | 17 | 4 | — | — | — |
| 65 | dev | MatterDimmableLight | large | 3 | 35 | 429/597 | 855 | 61 | 4 | — | — | — |
| 66 | dev | Serial_STD_Func_OnReceive | default | 3 | 20 | 133/228 | 337 | 19 | 4 | — | — | — |
| 67 | dev | AdvancedWebServer | default | 3 | 35 | 258/594 | 902 | 39 | 4 | — | — | — |
| 68 | dev | RMTReadXJT | default | 3 | 11 | 80/318 | 409 | 34 | 4 | — | — | — |
| 69 | dev | TouchInterrupt | build failed | 3 | 5 | 48/86 | 165 | 8 | 4 | 36 | table 20 + interactions | yes |
| 70 | dev | Zigbee_Temperature_Sensor | build failed | 3 | 31 | 240/377 | 655 | 19 | 4 | — | — | — |
| 71 | dev | HIDVendor | empty | 3 | 11 | 86/172 | 317 | 15 | 4 | — | — | — |
| 72 | dev | RMakerCustom | large | 3 | 33 | 217/399 | 686 | 25 | 4 | — | — | — |
| 73 | dev | SerialToSerialBTM | build failed | 3 | 26 | 175/208 | 389 | 17 | 3 + 1 prefix | — | — | — |
| 74 | dev | HTTPS_OTA_Update | default | 3 | 14 | 98/160 | 275 | 16 | 4 | — | — | — |
| 75 | dev | coap_switch | build failed | 3 | 32 | 202/350 | 542 | 41 | 4 | — | — | — |
| 76 | dev | MatterOnIdentify | large | 3 | 19 | 273/395 | 593 | 39 | 4 | — | — | — |
| 77 | dev | OnReceive_Demo | default | 3 | 338 | 246/255 | 408 | 30 | 4 | — | — | — |
| 78 | dev | HttpBasicAuth | default | 3 | 21 | 155/244 | 464 | 20 | 4 | — | — | — |
| 79 | dev | RMT_CPUFreq_Test | default | 3 | 55 | 183/183 | 304 | 2 | 4 | 56 | interactions | Lean |
| 80 | dev | Zigbee_Color_Dimmer_Switch | build failed | 3 | 18 | 149/366 | 602 | 45 | 4 | — | — | — |
| 81 | held | httpUpdate | default | 3 | 22 | 98/416 | 584 | 58 | 4 | — | — | — |
| 82 | held | httpUpdateSPIFFS | default | 3 | 22 | 98/219 | 393 | 16 | 4 | — | — | — |
| 83 | held | httpUpdateSecure | default | 3 | 22 | 96/276 | 496 | 21 | 4 | — | — | — |
| 84 | held | BasicOTA | default | 3 | 16 | 176/297 | 509 | 38 | 4 | — | — | — |
| 85 | held | FFat_Test | default | 3 | 45 | 458/791 | 1010 | 56 | 4 | 21 | table 8 | — |
| 86 | held | FFat_time | default | 3 | 43 | 427/743 | 990 | 46 | 4 | 21 | table 8 | — |
| 87 | held | WiFiProv | large | 3 | 7 | 74/173 | 282 | 13 | 4 | — | — | — |
| 88 | held | WiFiClientInsecure | default | 3 | 21 | 161/185 | 354 | 14 | 4 | — | — | — |
| 89 | held | WiFiClientPSK | default | 3 | 25 | 190/218 | 411 | 14 | 4 | — | — | — |
| 90 | held | WiFiClientSecure | default | 3 | 21 | 163/187 | 356 | 14 | 4 | — | — | — |
| 91 | held | WiFiClientSecureEnterprise | default | 3 | 75 | 298/347 | 595 | 21 | 4 | — | — | — |
| 92 | held | WiFiClientSecureProtocolUpgrade | default | 3 | 24 | 189/312 | 504 | 30 | 4 | — | — | — |
| 93 | held | WiFiClientShowPeerCredentials | default | 3 | 35 | 153/221 | 440 | 18 | 4 | — | — | — |
| 94 | held | WiFiClientTrustOnFirstUse | default | 3 | 27 | 218/521 | 763 | 51 | 4 | — | — | — |
| 95 | held | WebUpdater | default | 3 | 34 | 317/990 | 1324 | 106 | 4 | — | — | — |
| 96 | held | HWCDC_Events | default | 3 | 21 | 116/184 | 359 | 16 | 4 | — | — | — |
| 97 | held | ExternalWakeUp | build failed | 3 | 15 | 88/112 | 264 | 11 | 4 | 65 | boot | yes |
| 98 | held | SmoothBlink_ULP_Code | build failed | 3 | 13 | 313/316 | 444 | 5 | 4 | — | — | — |
| 99 | held | TimerWakeUp | default | 3 | 21 | 114/138 | 290 | 11 | 4 | 65 | boot | yes |
| 100 | held | TouchWakeUp | build failed | 3 | 15 | 101/132 | 278 | 15 | 4 | 1040 | boot | yes |
