"""Executable mathematical contracts. All external words are 32-bit, unsigned
unless explicitly sign extended. Packed lanes are low first."""

import z3 as z


def W(x):
    return z.BitVecVal(x, 32) if type(x) == int else x


def I(p, t, f):
    return z.If(p, W(t), W(f))


def flag(p):
    return I(p, 1, 0)


def lo(x, w=8, i=0):
    return z.ZeroExt(32 - w, z.Extract((i + 1) * w - 1, i * w, x))


def signed(x, w=8, i=0):
    return z.SignExt(32 - w, z.Extract((i + 1) * w - 1, i * w, x))


def mn(a, b):
    return I(z.ULT(a, b), a, b)


def mx(a, b):
    return I(z.UGT(a, b), a, b)


def sat(v, n=8):
    high = 2 ** (n - 1) - 1
    return lo(I(v > high, high, I(v < -high - 1, -high - 1, v)), n)


def magnitude(a):
    return sat(I(a < 0, -a, a))


def index(a, b, c):
    return I(z.And(c < a, c < b), 2, I(b < a, 1, 0))


def pack(*lanes):
    return z.ZeroExt(
        32 - 8 * len(lanes), z.Concat(*[z.Extract(7, 0, v) for v in reversed(lanes)])
    )


def bit(x, i):
    return lo(z.LShR(x, i), 1)


def signal(k, x, y, v):
    a, b, c, d = [signed(x, 8, i) for i in range(4)]
    p, q = signed(y), signed(y, 8, 1)
    if k == "abs":
        return magnitude(a)
    if k == "add":
        return sat(a + p)
    if k == "sub":
        return sat(a - p)
    if k == "mul":
        return sat(a * p >> 7)
    if k == "scale":
        return lo(a * p >> 8)
    if k == "shift":
        return sat(a * 4)
    if k == "dot":
        return a * p + b * q
    if k == "mean":
        return lo((a + b + c + d) / 4)
    if k == "power":
        return a * a + b * b + c * c
    if k == "minidx":
        return index(a, b, c)
    if k == "maxval":
        return lo(I(z.And(a >= b, a >= c), a, I(b > c, b, c)))
    if k == "absmax":
        return mx(magnitude(a), mx(magnitude(b), magnitude(c)))
    if k == "absmin":
        return index(magnitude(a), magnitude(b), magnitude(c))
    if k == "fir":
        return sat((a * p + b * q) >> 7)
    if k in ("corr", "conv"):
        if k == "corr":
            p, q = q, p
        return pack(sat(a * p >> 7), sat((a * q + b * p) >> 7), sat(b * q >> 7))
    if k == "mag":
        l, r = signed(x, 16), signed(x, 16, 1)
        return z.LShR(l * l + r * r, 17)
    if k == "quant":
        return pack(b, d)
    raise KeyError(k)


def control(k, x, y, t):
    a, b, p = lo(x), lo(y), lo(t)
    if k == "pid":
        total = (
            4 * signed(x, 16)
            - 2 * signed(x, 16, 1)
            + signed(y, 16)
            + 8 * signed(y, 16, 1)
        )
        return sat(total >> 3, 16)
    if k == "park":
        return (x >> 1) + (y >> 1)
    if k == "inverse":
        return (x >> 1) - (y >> 1)
    if k == "servo_angle":
        return 544 + z.UDiv(mn(x, 180) * 1856, 180)
    if k == "servo_ticks":
        return 2 * mn(mx(544, x), 2400) - 4
    if k == "servo_read":
        return z.UDiv((mn(2400, mx(x, 544)) - 543) * 180, 1856)
    if k == "calibrate":
        return z.UDiv(lo(x, 10) * 255, 1023)
    if k == "adc_mv":
        return z.UDiv(lo(x, 12) * lo(y, 16), 4096)
    if k == "pwm_us":
        return z.UDiv(x, 16)
    if k == "lerp":
        return a + ((b - a) * (p + 1)) / 256
    if k == "ease":
        f = I(a > 127, 255 - a, a)
        val = 2 * z.UDiv(f * (f + 1), 256)
        return I(a > 127, 255 - val, val)
    if k == "triangle":
        return I(a > 127, 510 - 2 * a, 2 * a)
    if k == "square":
        return I(z.Or(a < b, b == 255), 255, 0)
    if k == "beat":
        return lo((x - y) * lo(t, 16) * 280, 16, 1)
    if k == "dim":
        return I(a == 0, 0, 1 + z.UDiv(a * a, 256))
    if k == "bright":
        return 255 - z.UDiv((255 - a) * (256 - a), 256)
    raise KeyError(k)


def fold(t):
    r = z.LShR(t, 16) + lo(t, 16)
    return I(r > 65535, r - 65535, r)


def network(k, x, y, v):
    if k == "unicast":
        return flag(z.And(x != 0, x != -1, z.Extract(31, 28, x) != 14))
    if k == "netmask":
        return ~(z.LShR(W(-1), mn(x, 32)))
    if k == "broadcast":
        return I(z.UGE(y, 31), 0, x | ~network("netmask", y, y, y))
    if k == "contains":
        mask = network("netmask", v, v, v)
        return flag((x & mask) == (y & mask))
    if k == "iplen":
        n, h = lo(v, 16), lo(y, 4) * 4
        return flag(z.Not(z.Or(z.ULT(x, 20), z.ULT(x, h), h > n, z.ULT(x, n))))
    if k == "fragment":
        return lo(x, 13) * 8
    if k == "udplen":
        return flag(z.And(z.UGE(x, 8), lo(y, 16) >= 8, z.ULE(lo(y, 16), x)))
    if k == "segment":
        d = lo(x, 16) - lo(y, 4) * 4
        return I(d < 0, 0, d) + lo(v, 1) + lo(v, 1, 1)
    if k == "seq":
        return I(x == y, 1, I(x - y < 0, 0, 2))
    if k == "checksum":
        return fold(x)
    if k == "combine":
        return fold(lo(x, 16) + lo(y, 16) + lo(v, 16))
    if k == "mac":
        return flag(z.URem(x, 2) == 0)
    if k == "key":
        return I(lo(x, 2) == 0, 0, lo(x, 2) * 4 - 3)
    if k == "security":
        return 5 - 4 * lo(y, 1) + network("key", x, y, v)
    if k == "rto":
        return mn(10000, mx(10, lo(x, 16) + mx(4 * lo(y, 16), 5)))
    if k == "sample":
        r = z.UDiv(lo(x, 16) * 7 + lo(v, 16) + 7, 8)
        diff = r - lo(v, 16)
        d = z.UDiv(lo(y, 16) * 3 + I(diff < 0, -diff, diff) + 3, 4)
        return r + d * 65536
    if k == "window":
        return mn(65535, z.LShR(x, mn(y, 14)))
    raise KeyError(k)


def scheduling(k, x, y, v):
    if k == "delay":
        return flag(z.ULT(v - x, y))
    if k == "idle":
        return I(z.Or(x != 0, z.UGT(y, 1)), 0, v)
    if k == "timeout":
        rem = lo(v, 31)
        return flag(z.Or(z.And(v < 0, z.UGE(y, x)), z.UGE(y - x, rem)))
    if k == "state":
        return I(x != 0, I(y == 0, 2, 1), 0)
    if k == "inherit":
        return I(lo(x, 5) < lo(y, 5), lo(y, 5), lo(x, 5))
    if k == "disinherit":
        return lo(I(v == 1, y, x), 5)
    if k == "unblock":
        return I(x != 0, y, -1)
    if k == "event":
        return 32 - z.URem(x, 32)
    if k == "yield_ok":
        return flag((x | y | v) == 0)
    if k == "resched":
        return flag(z.Not(z.Or(x == 0, y != 0)))
    if k == "order":
        return I(z.Or(x == y, x - y == 2147483647), 1, I(x - y < 0, 0, 2))
    if k == "elapsed":
        return I(x - y < 0, -1, x - y)
    if k == "since":
        return I(z.ULT(x, y), 0, x - y)
    if k == "period":
        h = mx(1, x)
        return I(z.ULT(h, 32768), z.UDiv(32768 + z.LShR(h, 1), h), 1)
    if k == "ticks":
        return z.UDiv(lo(x, 16) * 32768 + 999, 1000)
    if k == "extend":
        return (lo(x, 16) + flag(lo(x, 1) != lo(y, 1, 15))) * 32768 + lo(y, 15)
    if k == "retry":
        return I(v == 0, I(z.ULT(x, y), -1, 10 + (x - y)), 0)
    raise KeyError(k)


def buffers(k, x, y, v):
    h, t = mn(x, 16), mn(y, 16)
    r, w = mn(x, 64), mn(y, 64)
    if k == "next":
        return z.URem(h + 1, 17)
    if k == "prev":
        return z.URem(h + 16, 17)
    if k == "depth":
        return I(v == 0, z.URem(t + 17 - h, 17), 17)
    if k == "slice":
        return I(z.Or(t < h, v != 0), 17 - h, t - h)
    if k == "occupied":
        return z.URem(64 + lo(y, 6) - lo(x, 6), 64)
    if k == "free":
        return z.URem(32 + lo(x, 6) - lo(y, 6), 64)
    if k == "full":
        return flag(z.URem(y + 1, 16) == z.URem(x, 16))
    if k == "grant":
        n = lo(v)
        fits = z.Or(z.And(w < r, n < r - w), z.And(w >= r, n <= 64 - w))
        return I(fits, w, I(z.And(w >= r, n < r), 0, -1))
    if k == "remaining":
        cut = I(w == 64, 0, w)
        space = I(z.Or(w < r, w == 64), I(r <= cut + 1, 0, r - cut - 1), 64 - w)
        return mn(space, v)
    if k == "contig":
        head = lo(x, 6)
        return I(head + w >= 64, 64 - w, 64 - head - w)
    if k == "enqueue":
        return I(z.UGE(y, 64 - r), 64 - r, y)
    if k == "dequeue":
        return mn(64 - lo(x, 6), mn(v, y))
    if k == "allocated":
        return I(w >= r, 0, mn(r - w, v))
    if k == "packet":
        return flag(z.ULE(v, mx(mn(x, y), x - mn(x, y))))
    if k == "front":
        return I(x != 0, 0, y)
    if k == "trim":
        return lo(y, 16) + I(z.UGT(lo(x, 16), v), lo(x, 16) - v, 0)
    raise KeyError(k)


def structures(k, x, y, v):
    a, b, c, d = [lo(x, 8, i) for i in range(4)]
    j = lo(y, 2)
    if k == "probe":
        return z.URem(256 + lo(y) - a, 256)
    if k == "position":
        return 1 + z.Concat(z.Extract(15, 0, y), z.Extract(15, 0, x))
    if k == "lookup":
        return I(a == lo(y), b, I(c == lo(y), d, -1))
    if k == "pop":
        return I(b > c, b + 256 * c, c + 256 * b)
    if k == "push":
        return I(a > lo(y), pack(a, b, lo(y)), pack(lo(y), b, a))
    if k == "swap":
        return pack(I(j == 0, d, a), I(j == 1, d, b), I(j == 2, d, c))
    if k == "insert":
        w = lo(v)
        return I(
            j == 0,
            pack(w, a, b, c),
            I(j == 1, pack(a, w, b, c), I(j == 2, pack(a, b, w, c), pack(a, b, c, w))),
        )
    if k == "erase":
        return pack(I(j == 0, b, a), I(j <= 1, c, b), I(j <= 2, d, c))
    if k == "copy":
        mask = W(1) << lo(v, 5)
        return I(bit(x, lo(y, 5)) == 0, x & ~mask, x | mask)
    if k == "toggle":
        return x ^ ((W(-1) << mn(y, 32)) ^ (W(-1) << mn(v, 32)))
    if k == "subset":
        return flag((x | y) == y)
    if k == "difference":
        return x ^ (x & y)
    if k == "ones":
        return sum(lo(x, 1, i) for i in range(8))
    if k == "inside":
        px, py = lo(v), lo(v, 8, 1)
        return flag(z.And(a <= px, px < a + lo(y), b <= py, py < b + lo(y, 8, 1)))
    if k == "intersection":
        left = mx(a, lo(y))
        right = mn(a + b, lo(y) + lo(y, 8, 1))
        return I(left < right, right - left, 0)
    if k == "center":

        def half(n):
            return I(n == 0, 0, z.UDiv(n - 1, 2))

        return a + half(lo(y)) + 65536 * (b + half(lo(y, 8, 1)))
    raise KeyError(k)
