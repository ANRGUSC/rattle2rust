int main() {
  for (seed = 0; seed < 3; seed++) {
    emit(0, 0);
    setup();
    for (cycleNo = 0; cycleNo < 8; cycleNo++) {
      emit(0, 1);
      loop();
    }
  }
}
