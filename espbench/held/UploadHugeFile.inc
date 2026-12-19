int main() {
  emit(0, 0);
  setup();
  for (cycleNo = 0; cycleNo < 10; cycleNo++) {
    emit(0, 1);
    loop();
  }
}
