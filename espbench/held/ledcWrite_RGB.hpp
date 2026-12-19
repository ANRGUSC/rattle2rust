using boolean = bool;
void hueToRGB(byte, byte);
void ledcAttach(u pin, u rate, u bits) {
  assert(bits == 8);
  emit(621, pin, rate);
}
void ledcWrite(u pin, u duty) { emit(614, pin, duty); }
struct ColorLog : Console {
  void println(const char *s) {
    emit(627, s[1] == 't' ? 2 : strstr(s, "255") ? 0 : 1);
  }
} colors;
#define Serial colors
