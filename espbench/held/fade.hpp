
using std::min;
void ledcAttachChannel(u pin, u freq, u bits, u chan) {
  assert(bits == 8 && chan == 0);
  emit(612, pin, freq);
}
void ledcAttach(u pin, u freq, u bits) {
  assert(bits == 12);
  emit(613, pin, freq);
}
void ledcWrite(u pin, u duty) { emit(614, pin, duty); }
void ledcWriteChannel(u chan, u duty) { emit(615, chan, duty); }
