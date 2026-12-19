int main() {
  emit(0, 0);
  setup();
  for (u i = 0; i < 260; i++) {
    emit(0, 1);
    loop();
  }
}
