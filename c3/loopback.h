// Isolated bench only. Connect GPIO6 -> GPIO4 and GPIO7 -> GPIO5.
static void pulse(unsigned index) {
  digitalWrite(6 + index, LOW);
  delay(2);
  digitalWrite(6 + index, HIGH);
  delay(2);
}
static void prepareLoopback() {
  Serial.println("R2R fixture GPIO6-4 GPIO7-5");
  for (unsigned p = 6; p <= 7; ++p) {
    pinMode(p, OUTPUT);
    digitalWrite(p, HIGH);
  }
  delay(20);
}
// Generate edges while the consumer is occupied, then let loop drain them.
static void stimulate(uint32_t round) {
  if (round == 0) {
    for (unsigned i = 0; i < 5; ++i)
      pulse(i % 2);
  } else if (round == 1) {
    for (unsigned i = 0; i < 40; ++i)
      pulse(i % 2);
  }
}
