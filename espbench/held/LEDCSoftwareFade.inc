int main() {
  emit(0, 0);
  setup();
  for (u j = 0; j < 210; j++) {
    emit(0, 1);
    loop();
  }
}
