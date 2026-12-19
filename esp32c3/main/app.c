#include <stdio.h>
extern int rattle_self_test(void);

void app_main(void) {
    int failure = rattle_self_test();
    if (failure) {
        printf("Rattle2Rust failed check %d\n", failure);
    } else {
        puts("Rattle2Rust passed all four checks");
    }
}
