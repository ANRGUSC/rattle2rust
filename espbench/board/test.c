#include "rattle.h"
static uint32_t state[128], calls, index_addr, delay_count, fail;
_Noreturn void abort(void) { __builtin_trap(); }
uint32_t r2r_device(uint32_t op, uint32_t a, uint32_t b) {
  ++calls;
  if (op == 1 && a != 115200)
    fail = 1;
  if (op == 2)
    ++delay_count;
  if (op == 11)
    return 155;
  if (op == 12)
    return 234;
  if (op == 3 &&
      ((a == 1 && b != 155) || (a == 2 && b != 234) || (a == 7 && b != 0)))
    fail = 2;
  if (op == 20)
    return UINT32_MAX;
  if (op == 21 && a != 0)
    fail = 3;
  if (op == 25 && a != ++index_addr)
    fail = 4;
  if (op == 26)
    return 2;
  return 0;
}
int rattle_self_test(void) {
  r2r_event(state, 0, 0);
  r2r_event(state, 1, 0);
  if (fail)
    return fail;
  if (calls != EXPECTED || delay_count != 1 || index_addr != ADDRESSES)
    return 5;
  return 0;
}
