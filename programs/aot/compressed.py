"""Expand the compressed forms in the linked RV32IMC functions.

Keep the original instruction length in machine.py for links and fall-through.
Reject other encodings, including RV64-only forms and reserved shift counts.
"""


def expand(w):
    q, f = w & 3, w >> 13
    d, b = w >> 7 & 31, w >> 2 & 31
    r, t = (d & 7) + 8, (b & 7) + 8
    top = w >> 12 & 1
    imm = b - 32 * top

    def i(op, rd, fn, rs, k):
        return op | (rd << 7) | (fn << 12) | (rs << 15) | ((k & 4095) << 20)

    def reg(rd, rs, rt, fn=0, g=0):
        return 51 | (rd << 7) | (fn << 12) | (rs << 15) | (rt << 20) | (g << 25)

    if q == 0 and f in (2, 6):
        k = ((w >> 5 & 1) << 6) | ((w >> 10 & 7) << 3) | ((w >> 6 & 1) << 2)
        if f == 2:
            return i(3, t, 2, r, k)
        return (
            35 | ((k & 31) << 7) | (2 << 12) | (r << 15) | (t << 20) | ((k >> 5) << 25)
        )
    if q == 1:
        if f == 0:
            return i(19, d, 0, d, imm)
        if f == 2 and d:
            return i(19, d, 0, 0, imm)
        if f == 3 and d not in (0, 2) and imm:
            return 55 | (d << 7) | ((imm & 0xFFFFF) << 12)
        if f == 4:
            mode = w >> 10 & 3
            if mode == 2:
                return i(19, r, 7, r, imm)
            if mode < 2 and not top:
                return i(19, r, 5, r, b + (mode << 10))
            if mode == 3 and not top:
                j = w >> 5 & 3
                return reg(r, r, t, (0, 4, 6, 7)[j], 32 if j == 0 else 0)
        if f in (1, 5):
            off = (
                ((-top) << 11)
                | ((w >> 11 & 1) << 4)
                | ((w >> 9 & 3) << 8)
                | ((w >> 8 & 1) << 10)
                | ((w >> 7 & 1) << 6)
                | ((w >> 6 & 1) << 7)
                | ((w >> 3 & 7) << 1)
                | ((w >> 2 & 1) << 5)
            )
            return (
                111
                | (int(f == 1) << 7)
                | (off & 0xFF000)
                | ((off >> 11 & 1) << 20)
                | ((off >> 1 & 1023) << 21)
                | (top << 31)
            )
        if f in (6, 7):
            off = (
                ((-top) << 8)
                | ((w >> 10 & 3) << 3)
                | ((w >> 5 & 3) << 6)
                | ((w >> 3 & 3) << 1)
                | ((w >> 2 & 1) << 5)
            )
            return (
                99
                | ((off >> 11 & 1) << 7)
                | ((off >> 1 & 15) << 8)
                | ((f - 6) << 12)
                | (r << 15)
                | ((off >> 5 & 63) << 25)
                | (top << 31)
            )
    if q == 2 and d:
        if f == 0 and not top:
            return i(19, d, 1, d, b)
        if f == 4:
            if b:
                return reg(d, d if top else 0, b)
            return i(103, top, 0, d, 0)
    raise ValueError(("unsupported compressed instruction", hex(w)))
