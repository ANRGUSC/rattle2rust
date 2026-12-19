#pragma once
#include <stdint.h>

// The caller holds the same lock around every push, pop and statistics read.
struct InterruptEvent {
  uint32_t arg, ms;
};
template <uint32_t N> struct Ring {
  static_assert(N > 0 && N <= 65536);
  InterruptEvent slots[N]{};
  uint32_t head = 0, used = 0, dropped = 0;
  bool push(InterruptEvent item) {
    if (used == N) {
      ++dropped;
      return false;
    }
    slots[(head + used) % N] = item;
    ++used;
    return true;
  }
  bool pop(InterruptEvent &item) {
    if (!used)
      return false;
    item = slots[head];
    head = (head + 1) % N;
    --used;
    return true;
  }
};
