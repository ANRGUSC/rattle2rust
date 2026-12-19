// Independent timer source for full-system QEMU. GPIO remains unconnected.
static volatile uint32_t burst = 0, issued = 0;
static hw_timer_t *generator;
static void ARDUINO_ISR_ATTR tick() {
  if (issued < burst) {
    interrupt(reinterpret_cast<void *>(uintptr_t(issued % 2)));
    issued = issued + 1;
  }
}
static void prepareLoopback() {
  generator = timerBegin(1000000);
  check(generator != nullptr);
  timerAttachInterrupt(generator, tick);
  timerAlarm(generator, 2000, true, 0);
}
static void stimulate(uint32_t round) {
  if (round > 1)
    return;
  portENTER_CRITICAL(&lock);
  issued = 0;
  burst = round == 0 ? 5 : 40;
  portEXIT_CRITICAL(&lock);
  const uint32_t start = millis();
  for (;;) {
    portENTER_CRITICAL(&lock);
    bool done = issued == burst;
    portEXIT_CRITICAL(&lock);
    if (done)
      break;
    check(millis() - start < 3000);
    delay(1);
  }
  if (round == 1)
    timerEnd(generator);
}
