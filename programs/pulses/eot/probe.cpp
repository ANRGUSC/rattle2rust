#include <cstdio>
#include <cstdlib>
#include <cstring>
#include "device.cpp"

static_assert(sizeof(u) == 4);
static u replies[3], position, calls;

extern "C" void unexpected() { std::abort(); }

extern "C" u operation(u code, u x, u y) {
    u r = 0xdead0000u ^ (calls++ * 0x9e3779b9u);
    if (code == 970 || code == 974) {
        if (position >= 3) std::abort();
        r = replies[position++];
    }
    std::printf("%u %u %u %u\n", code, x, y, r);
    return r;
}

int main() {
    unsigned char before[sizeof blink_1s_rmt_data];
    std::memcpy(before, blink_1s_rmt_data, sizeof before);
    while (std::scanf("%u %u %u", replies, replies+1, replies+2) == 3) {
        position = calls = 0;
        setup();
        if (position != 3) std::abort();
        auto n = calls;
        for (int i = 0; i < 4; ++i) loop();
        if (calls != n || std::memcmp(before, blink_1s_rmt_data, sizeof before)) std::abort();
        std::puts("RETURN");
    }
}
