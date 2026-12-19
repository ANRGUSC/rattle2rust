#include "rattle.h"
#include "ring.h"
#include "selection.h"
#include <Arduino.h>
#include <Preferences.h>
#include <Wire.h>

#if !CONFIG_IDF_TARGET_ESP32C3
#error "Pin map is specific to ESP32-C3"
#endif

static uint32_t state[128], delivered, lastReport, polls;
static Ring<32> queue;
static portMUX_TYPE lock = portMUX_INITIALIZER_UNLOCKED;
static Preferences prefs;
static hw_timer_t *timer;
static bool alarmPending, handling;
static InterruptEvent current;

static void ARDUINO_ISR_ATTR interrupt(void *arg) {
  portENTER_CRITICAL_ISR(&lock);
  queue.push({uint32_t(uintptr_t(arg)), millis()});
  portEXIT_CRITICAL_ISR(&lock);
}
static void ARDUINO_ISR_ATTR signalReady() { interrupt(nullptr); }
static int pin(uint32_t logical) {
  switch (logical) {
  case 16:
  case 23:
    return 4;
  case 17:
  case 18:
    return 5;
  case 0:
    return 3;
  default:
    abort();
  }
}
static void check(bool ok) {
  if (!ok) {
    Serial.println("R2R device error");
    abort();
  }
}
extern "C" uint32_t r2r_device(uint32_t op, uint32_t a, uint32_t b) {
  switch (op) {
  case 1:
    check(a == 115200);
    break; // UART already started for diagnostics
  case 2:
    delay(a);
    break;
  case 3:
    Serial.printf("R2R value %u %u\n", unsigned(a), unsigned(b));
    break;
  case 5:
    Serial.printf("I2C error %u address %u\n", unsigned(a), unsigned(b));
    break;
  case 7:
    Serial.println();
    break;
  case 9:
  case 606:
  case 618:
  case 627:
    Serial.printf("R2R message %u %u\n", unsigned(op), unsigned(a));
    break;
  case 10:
    analogReadResolution(a);
    break;
  case 11:
    return analogRead(a);
  case 12:
    return analogReadMilliVolts(a);
  case 19:
    check(prefs.begin("my-app", false));
    break;
  case 20:
    return prefs.getUInt("counter", 0);
  case 21:
    check(prefs.putUInt("counter", a) == 4);
    break;
  case 22:
    prefs.end();
    break;
  case 23:
    ESP.restart();
    break;
  case 24:
    check(Wire.begin(4, 5));
    break;
  case 25:
    Wire.beginTransmission(uint8_t(a));
    break;
  case 26:
    return Wire.endTransmission(bool(a));
  case 36:
    check(b == 2);
    pinMode(pin(a), INPUT_PULLUP);
    break;
  case 38:
    return digitalRead(pin(a));
  case 57:
    Serial.print(a);
    break;
  case 59:
    return handling ? current.ms : millis();
  case 84:
    Serial.println(" ms");
    break;
  case 87:
    Serial.print(a == 29 ? "Alarm " : " at ");
    break;
  case 108:
    timer = timerBegin(a);
    check(timer != nullptr);
    break;
  case 109:
    timerAttachInterrupt(timer, signalReady);
    break;
  case 110:
    timerAlarm(timer, a, b, 0);
    break;
  case 111:
    timerEnd(timer);
    timer = nullptr;
    break;
  // Timer state belongs exclusively to the consumer task.
  case 114:
  case 115:
  case 116:
  case 117:
    break;
  case 118:
    alarmPending = false;
    break;
  case 119:
    alarmPending = true;
    break;
  case 120: {
    bool v = alarmPending;
    alarmPending = false;
    return v;
  }
  case 600:
  case 601:
    check(b == 2);
    attachInterruptArg(pin(a), interrupt,
                       reinterpret_cast<void *>(uintptr_t(pin(a) - 4)),
                       FALLING);
    break;
  case 602:
    detachInterrupt(pin(a));
    break;
  case 603:
    Serial.printf("Button GPIO%d ready\n", pin(a));
    break;
  case 604:
  case 605:
    Serial.printf("R2R button %u %u\n", unsigned(op == 605 ? a - 16 : a - 1),
                  unsigned(b));
    break;
  case 612:
    check(ledcAttachChannel(a, b, 8, 0));
    break;
  case 613:
    check(ledcAttach(a, b, 12));
    break;
  case 614:
    check(ledcWrite(a, b));
    break;
  case 615:
    check(ledcWriteChannel(a, b));
    break;
  case 616:
    check(ledcFade(4, a, b, 3000));
    break;
  case 617:
    check(ledcFadeWithInterrupt(4, a, b, 3000, signalReady));
    break;
  case 619:
    check(sigmaDeltaAttach(pin(a), b));
    break;
  case 620:
    check(sigmaDeltaWrite(pin(a), b));
    break;
  case 621:
    check(ledcAttach(a, b, 8));
    break;
  case 622:
    return ledcChangeFrequency(2, a, b) != 0;
  case 623:
    Serial.println("LEDC frequency limits");
    break;
  case 624:
  case 625:
    Serial.printf("%u %u %u\n", unsigned(op), unsigned(a), unsigned(b));
    break;
  case 626:
    check(ledcDetach(a));
    break;
  default:
    abort();
  }
  return 0;
}

#ifdef R2R_TIMER_TEST
#include "stimulus.h"
#elif defined(R2R_LOOPBACK)
#include "loopback.h"
#endif

void setup() {
  Serial.begin(115200);
  Serial.printf("R2R boot %s\n", R2R_NAME);
#if defined(R2R_LOOPBACK) || defined(R2R_TIMER_TEST)
  prepareLoopback();
#endif
  r2r_event(state, 0, 0);
}

void loop() {
#if defined(R2R_LOOPBACK) || defined(R2R_TIMER_TEST)
  stimulate(polls);
#endif
  // Bound the drain so an interrupt storm cannot starve the poll.
  for (unsigned n = 0; n < 32; ++n) {
    portENTER_CRITICAL(&lock);
    bool ok = queue.pop(current);
    portEXIT_CRITICAL(&lock);
    if (!ok)
      break;
    handling = true;
    r2r_event(state, 2, current.arg);
    handling = false;
    ++delivered;
  }
  r2r_event(state, 1, 0);
  ++polls;
#if defined(R2R_LOOPBACK) || defined(R2R_TIMER_TEST)
  if (polls <= 3) {
    portENTER_CRITICAL(&lock);
    uint32_t drops = queue.dropped;
    portEXIT_CRITICAL(&lock);
    Serial.printf("R2R sample %lu %lu %lu %lu %lu %lu %lu\n",
                  (unsigned long)polls, (unsigned long)delivered,
                  (unsigned long)drops, (unsigned long)state[0],
                  (unsigned long)state[1], (unsigned long)state[2],
                  (unsigned long)state[3]);
  }
#endif
  uint32_t now = millis();
  if (now - lastReport >= 1000) {
    lastReport = now;
    portENTER_CRITICAL(&lock);
    uint32_t lost = queue.dropped, pending = queue.used;
    portEXIT_CRITICAL(&lock);
    Serial.printf("R2R live %s %lu %lu %lu %lu %lu %lu\n", R2R_NAME,
                  (unsigned long)polls, (unsigned long)delivered,
                  (unsigned long)pending, (unsigned long)lost,
                  (unsigned long)state[0], (unsigned long)state[1]);
  }
  delay(1);
}
