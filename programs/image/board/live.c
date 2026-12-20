#include <stdint.h>
#include <stdio.h>
static uint32_t arena[32768];
extern uint32_t run_live(uint32_t *arena);
void record_call(uint32_t pc, const uint32_t *args) {
    printf("APP call %lx", (unsigned long)pc);
    for (int i=0; i<8; ++i) printf(" %lx", (unsigned long)args[i]);
    puts("");
}
void record_word(uint32_t j, uint32_t v) {
    printf("APP word %lx %lx\n", (unsigned long)j, (unsigned long)v);
}
void app_main(void) {
    printf("APP build %s\n", R2R_ID);
    uint32_t n = run_live(arena);
    printf("APP done %lu\n", (unsigned long)n);
}
