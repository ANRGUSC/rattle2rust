int main() {
  for (seed = 0; seed < 3; seed++) {
    emit(0, 0);
    setup();
    emit(0, 1);
    loop();
  }
}
