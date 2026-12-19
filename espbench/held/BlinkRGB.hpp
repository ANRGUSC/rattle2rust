#define RGB_BUILTIN 8
#define RGB_BRIGHTNESS 64
void rgbLedWrite(u pin, u r, u g, u b) {
  emit(607, pin, (r << 16) | (g << 8) | b);
}
