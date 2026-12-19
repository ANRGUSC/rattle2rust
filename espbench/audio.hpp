#if defined(CASE_ES8388_loopback) || defined(CASE_Record_to_WAV)
enum {
  I2S_MODE_STD,
  I2S_SLOT_MODE_MONO,
  I2S_SLOT_MODE_STEREO,
  I2S_STD_SLOT_LEFT,
  I2S_STD_SLOT_BOTH,
  I2S_DATA_BIT_WIDTH_16BIT = 16,
  I2S_DATA_BIT_WIDTH_32BIT = 32,
  FILE_WRITE = 1
};
struct AudioConsole : Console {
  void println(const char *s) {
    const char *labels[] = {
        "Initializing I2C bus...",
        "Initializing I2S bus...",
        "Failed to initialize I2S bus!",
        "Initializing ES8388...",
        "Failed to initialize ES8388!",
        "Recording 10 seconds of audio data...",
        "Recording complete. Playing audio data in 3 seconds.",
        "Playing audio data...",
        "Application complete.",
        "I2S bus initialized.",
        "Initializing SD card...",
        "Failed to set SD pins!",
        "Failed to initialize SD card!",
        "SD card initialized.",
        "Recording 5 seconds of audio data...",
        "Failed to open file for writing!",
        "Writing audio data to file...",
        "Failed to write audio data to file!"};
    for (u i = 0; i < 18; i++)
      if (!strcmp(s, labels[i])) {
        emit(393, i);
        return;
      }
    abort();
  }
} audioConsole;
#define Serial audioConsole
struct {
  void begin(u sda, u scl, u f) {
    assert(f == 400000);
    emit(394, sda, scl);
  }
} audioWire;
#define Wire audioWire
byte wav[128];
struct Recorder {
  byte *recordWAV(u sec, size_t *n) {
    *n = emit(395, sec, 0, 44 + seed * 11);
    for (u i = 0; i < *n; i++)
      wav[i] = seed + i;
    return wav;
  }
};
struct I2SClass : Recorder {
  void setPins(u a, u b, int c, u d, int m = -1) {
    emit(396, a, b);
    emit(397, c, d);
    emit(398, m);
  }
  bool begin(u mode, u rate, u bits, u slots, u side) {
    assert(!mode);
    emit(399, slots, side);
    return emit(400, rate, bits, seed != 0);
  }
};
struct ES8388 : Recorder {
  bool begin(I2SClass &) { return emit(401, 0, 0, seed != 1); }
  void playWAV(byte *p, u n) {
    assert(p == wav);
    emit(402, n);
  }
};
struct File {
  bool valid;
  operator bool() { return valid; }
  u write(byte *p, u n) {
    assert(p == wav);
    return emit(403, n, 0, seed == 4 ? n - 1 : n);
  }
  void close() { emit(404); }
};
struct {
  bool setPins(u clk, u cmd, u pin) {
    assert(pin == 40);
    return emit(405, clk, cmd, seed != 1);
  }
  bool begin(const char *s, bool one) {
    assert(!strcmp(s, "/sdcard"));
    return emit(406, one, 0, seed != 2);
  }
  File open(const char *s, u mode) {
    assert(!strcmp(s, "/test.wav"));
    return {bool(emit(407, mode, 0, seed != 3))};
  }
} SD_MMC;
#endif
