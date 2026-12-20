#include <stdint.h>
#include <stdio.h>
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
extern uint32_t evaluate(uint32_t i, uint32_t *arena);
extern uint32_t cases(void);
static uint32_t arena[32768];
void app_main(void) {
    uint32_t n = cases();
    printf("R2R build %s\n", R2R_ID);
    printf("R2R begin %lu\n",(unsigned long)n);
    for (uint32_t i=0;i<n;i++) {
        uint32_t status=evaluate(i,arena);
        printf("R2R image %lu %lu\n",(unsigned long)i,(unsigned long)status);
        if (status) return;
        vTaskDelay(1);
    }
    printf("R2R pass %lu\n",(unsigned long)n);
}
