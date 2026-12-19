#include <stdint.h>
extern uint32_t r2r_accumulate(uint32_t, uint32_t, uint32_t);
extern uint32_t r2r_greater(uint32_t, uint32_t);
extern uint32_t r2r_increase(uint32_t);

int rattle_self_test(void) {
    if (r2r_accumulate(UINT32_MAX, 3, 7) != 4) return 1;
    if (r2r_greater(UINT32_MAX, 1) != UINT32_MAX) return 2;
    if (r2r_greater(1, 7) != 7) return 3;
    if (r2r_increase(4095) != 4096) return 4;
    return 0;
}
