#include "interrupts.hpp"
struct Boot {
  Boot() { emit(0, 0); }
} boot;
