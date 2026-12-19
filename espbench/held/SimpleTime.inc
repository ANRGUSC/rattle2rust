int main() {
  emit(0, 0);
  setup();
  for (cycleNo = 0; cycleNo < 6; cycleNo++) {
    if (cycleNo == 1) {
      emit(0, 2);
      adjust(nullptr);
    }
    emit(0, 1);
    loop();
  }
}
