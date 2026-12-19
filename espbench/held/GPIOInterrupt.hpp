#include "interrupts.hpp"

void attachInterrupt(u pin, void (*f)(), u edge) {
  attachInterrupt(pin, Action(f), edge);
}
