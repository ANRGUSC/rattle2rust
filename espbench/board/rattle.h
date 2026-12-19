#pragma once
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// One zeroed array per instance. Dispatch serially. No reentry from r2r_device.
void r2r_event(uint32_t state[128], uint32_t event, uint32_t arg);
uint32_t r2r_device(uint32_t op, uint32_t a, uint32_t b);
#ifdef __cplusplus
}
#endif
