#define CONFIG_IDF_TARGET_ESP32C3 1
u cpu = 160;
u getCpuFrequencyMhz() { return emit(638, 0, 0, cpu); }
u getXtalFrequencyMhz() { return emit(639, 0, 0, 40); }
u getApbFrequency() { return emit(640, 0, 0, std::min(cpu, 80u) * 1000000); }
void setCpuFrequencyMhz(u n) {
  cpu = n;
  emit(641, n);
}
struct Clocks : Console {
  void updateBaudRate(u n) { emit(642, n); }
  void printf(const char *, u n) { emit(643, n); }
  void print(u n) { emit(57, n); }
  void print(const char *s) { emit(644, *s); }
  void println(const char *s) { emit(645, *s, s[1]); }
} clocks;
#define Serial clocks
