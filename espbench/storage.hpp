#ifdef CASE_eeprom_class
struct EEPROMClass {
  u id, word = 0;
  EEPROMClass(const char *name) : id(name[6] - '0') {}
  bool begin(u n) { return emit(428, id, n, 1); }
  void writeString(u pos, const char *n) {
    assert(pos == 0 && !strcmp(n, "Teo Swee Ann"));
    word = 1;
    emit(429, id, word);
  }
  void put(u pos, double height) {
    assert(!pos);
    word = u(height * 10 + 0.5);
    emit(429, id, word);
  }
  void put(u pos, u age) {
    assert(!pos);
    word = age;
    emit(429, id, word);
  }
  void get(u pos, char *p) {
    assert(!pos);
    strcpy(p, emit(430, id, 0, word) ? "Teo Swee Ann" : "");
  }
  void get(u pos, double &v) {
    assert(!pos);
    v = emit(430, id, 0, word) / 10.0;
  }
  void get(u pos, u &v) {
    assert(!pos);
    v = emit(430, id, 0, word);
  }
};
struct StorageLog : Console {
  void print(const char *s) { emit(431, s[0]); }
  void println(const char *s) {
    const char *labels[] = {"",
                            "Teo Swee Ann",
                            "Testing EEPROMClass\n",
                            "------------------------------------\n",
                            "Done!",
                            "Failed to initialize NAMES",
                            "Failed to initialize HEIGHT",
                            "Failed to initialize AGE",
                            "Restarting..."};
    for (u i = 0; i < 9; i++)
      if (!strcmp(s, labels[i])) {
        emit(432, i);
        return;
      }
    abort();
  }
  void println(double v) { emit(433, u(v * 10 + 0.5)); }
  void println(u v) { emit(8, v); }
} storageLog;
#define Serial storageLog
#endif
#ifdef CASE_eeprom_extra
// Model the device's 32-bit long slots even on LP64 hosts.
u offset32(u a) {
  if (a >= 15 + 2 * sizeof(long))
    return a - 2 * (sizeof(long) - 4);
  if (a >= 15 + sizeof(long))
    return a - (sizeof(long) - 4);
  return a;
}
template <class T> uint64_t bits(T x) {
  uint64_t b = 0;
  memcpy(&b, &x, sizeof(x));
  return b;
}
u textId(String s) {
  if (s == "I love ESP32.")
    return 1;
  if (s == "Thank You Espressif!")
    return 2;
  abort();
}
struct Values {
  byte data[1000]{};
  bool begin(u n) { return emit(434, n, 0, 1); }
  template <class T> void store(u a, T x) {
    a = offset32(a);
    assert(a + sizeof(x) <= sizeof(data));
    memcpy(data + a, &x, sizeof(x));
    emit(435, a, sizeof(x));
    emit(436, u(bits(x)), bits(x) >> 32);
  }
  template <class T> T load(u a) {
    a = offset32(a);
    assert(a + sizeof(T) <= sizeof(data));
    T x;
    memcpy(&x, data + a, sizeof(T));
    auto lo = emit(437, a, sizeof(T), bits(x));
    auto hi = emit(438, 0, 0, bits(x) >> 32);
    uint64_t v = (uint64_t(hi) << 32) | lo;
    memcpy(&x, &v, sizeof(T));
    return x;
  }
#define TYPE_IO(Name, T)                                                       \
  void write##Name(u a, T x) { store(a, x); }                                  \
  T read##Name(u a) { return load<T>(a); }
  TYPE_IO(Byte, byte)
  TYPE_IO(Char, char) TYPE_IO(UChar, byte) TYPE_IO(Short, int16_t)
      TYPE_IO(UShort, uint16_t) TYPE_IO(Int, int32_t) TYPE_IO(UInt, u)
          TYPE_IO(Long, int32_t) TYPE_IO(ULong, u) TYPE_IO(Long64, int64_t)
              TYPE_IO(ULong64, uint64_t) TYPE_IO(Float, float)
                  TYPE_IO(Double, double) TYPE_IO(Bool, bool)
#undef TYPE_IO
                      void writeString(u a, String s) {
    a = offset32(a);
    assert(a + s.size() < 1000);
    memcpy(data + a, s.c_str(), s.size() + 1);
    emit(439, a, textId(s));
  }
  String readString(u a) {
    a = offset32(a);
    auto s = String((char *)data + a);
    emit(440, a, 0, textId(s));
    return s;
  }
  void commit() { emit(441); }
} values;
#define EEPROM values
struct ValueLog : Console {
  void println(const char *s) {
    assert(!strcmp(s, "\nTesting EEPROM Library\n"));
    emit(442);
  }
  void println(String s) { emit(443, textId(s)); }
  template <class T> void println(T x, u precision = 0) {
    emit(444, sizeof(T), precision);
    emit(445, bits(x), bits(x) >> 32);
  }
  void printf(const char *s, u x) { emit(446, *s == '0', x); }
} valueLog;
#define Serial valueLog
#endif
