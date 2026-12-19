// Link one of AnalogRead, WireScan, or StartCounter at a time.
#include "rattle.h"
#include <Arduino.h>
#include <Preferences.h>
#include <Wire.h>
static Preferences prefs;
static uint32_t state[128];

uint32_t r2r_device(uint32_t op, uint32_t a, uint32_t b) {
  switch (op) {
  case 1:
    Serial.begin(a);
    break;
  case 2:
    delay(a);
    break;
  case 3:
    switch (a) {
    case 1:
      Serial.printf("ADC analog value = %d\n", int(b));
      break;
    case 2:
      Serial.printf("ADC millivolts value = %d\n", int(b));
      break;
    case 7:
      Serial.printf("Current counter value: %u\n", unsigned(b));
      break;
    case 8:
      Serial.printf("I2C device found at address 0x%02X\n", unsigned(b));
      break;
    default:
      abort();
    }
    break;
  case 5:
    Serial.printf("Error %d at address 0x%02X\n", int(a), unsigned(b));
    break;
  case 7:
    Serial.println();
    break;
  case 9:
    switch (a) {
    case 1:
      Serial.println("Scanning for I2C devices ...");
      break;
    case 2:
      Serial.println("No I2C devices found");
      break;
    case 4:
      Serial.println("Restarting in 10 seconds...");
      break;
    default:
      abort();
    }
    break;
  case 10:
    analogReadResolution(a);
    break;
  case 11:
    return analogRead(a);
  case 12:
    return analogReadMilliVolts(a);
  case 19:
    prefs.begin("my-app", false);
    break;
  case 20:
    return prefs.getUInt("counter", 0);
  case 21:
    prefs.putUInt("counter", a);
    break;
  case 22:
    prefs.end();
    break;
  case 23:
    ESP.restart();
    break;
  case 24:
    Wire.begin();
    break;
  case 25:
    Wire.beginTransmission(uint8_t(a));
    break;
  case 26:
    return Wire.endTransmission(bool(a));
  default:
    abort();
  }
  return 0;
}
void setup() { r2r_event(state, 0, 0); }
void loop() { r2r_event(state, 1, 0); }
