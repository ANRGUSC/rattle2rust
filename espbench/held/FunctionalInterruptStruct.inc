int main() {
  emit(0, 0);
  setup();
  for (cycleNo = 0; cycleNo < 12; cycleNo++) {
    ticks += 2100;
    for (u j = 0; j < cycleNo % 4; j++) {
      u which = (cycleNo + j) % 2;
      auto &f = hooks[which ? 17 : 16];
      if (f) {
        emit(0, 2, which);
        f();
      }
    }
    emit(0, 1);
    loop();
  }
  fflush(stdout);
  std::_Exit(0);
}
