int main() {
  emit(0, 0);
  setup();
  for (u i = 0; i < 9; i++) {
    if (i % 2) {
      emit(0, 2);
      done();
    }
    emit(0, 1);
    loop();
  }
}
