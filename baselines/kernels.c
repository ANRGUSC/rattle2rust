typedef unsigned u32;
u32 greater(u32 a, u32 b) { return a > b ? a : b; }
u32 accumulate(u32 x, u32 y, u32 z) { return x * y + z; }
u32 increase(u32 x) { return x + 1; }
u32 filter(u32 a, u32 b, u32 c) { return 9*a + 3*b + c; }
u32 kind(u32 h) {
    unsigned k = (h >> 8) & 15;
    return k == 1 ? 128 : k == 3 ? 256 : 0;
}
