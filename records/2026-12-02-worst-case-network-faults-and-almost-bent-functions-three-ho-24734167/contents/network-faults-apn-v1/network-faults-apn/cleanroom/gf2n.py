"""Clean-room GF(2^n) arithmetic (gate referee). Written without reading lab verifiers."""
import numpy as np

# Irreducible polynomials chosen by the referee (checked irreducible below by brute force).
POLY = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011,
        8: 0b100011101, 9: 0b1000010001, 10: 0b10000001001, 11: 0b100000000101,
        12: 0b1000001010011, 13: 0b10000000011011, 14: 0b100010001000011,
        15: 0b1000000000000011, 16: 0b10001000000001011, 17: 0b100000000000001001,
        19: 0b10000000000000100111, 21: 0b1000000000000000000101}


def clmul_mod(a, b, n, poly):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> n & 1:
            a ^= poly
    return r


class Field:
    def __init__(self, n):
        self.n = n
        self.q = q = 1 << n
        self.poly = POLY[n]
        # find primitive element by brute force: order q-1
        fac = factor(q - 1)
        g = 2
        while True:
            if all(self.pow_scalar(g, (q - 1) // p) != 1 for p in fac):
                break
            g += 1
        self.g = g
        exp = np.zeros(2 * q, dtype=np.int64)
        x = 1
        for i in range(q - 1):
            exp[i] = x
            x = clmul_mod(x, g, n, self.poly)
        assert x == 1
        exp[q - 1:2 * (q - 1)] = exp[:q - 1]
        log = np.full(q, -1, dtype=np.int64)
        log[exp[:q - 1]] = np.arange(q - 1)
        assert (log[1:] >= 0).all(), "polynomial not irreducible / element not primitive"
        self.exp, self.log = exp, log
        # trace: Tr(x)=x+x^2+...; compute on basis vectors then linear
        mask = 0
        for i in range(n):
            t = 0
            y = 1 << i
            for _ in range(n):
                t ^= y
                y = clmul_mod(y, y, n, self.poly)
            assert t in (0, 1)
            mask |= t << i
        self.trmask = mask

    def pow_scalar(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = clmul_mod(r, a, self.n, self.poly)
            a = clmul_mod(a, a, self.n, self.poly)
            e >>= 1
        return r

    def mul(self, a, b):
        a = np.asarray(a, dtype=np.int64); b = np.asarray(b, dtype=np.int64)
        out = self.exp[(self.log[np.maximum(a, 1)] + self.log[np.maximum(b, 1)]) % (self.q - 1)]
        return np.where((a == 0) | (b == 0), 0, out)

    def power(self, a, e):
        a = np.asarray(a, dtype=np.int64)
        out = self.exp[(self.log[np.maximum(a, 1)] * e) % (self.q - 1)]
        if e == 0:
            return np.ones_like(a)
        return np.where(a == 0, 0, out)

    def inv(self, a):
        a = np.asarray(a, dtype=np.int64)
        out = self.exp[(-self.log[np.maximum(a, 1)]) % (self.q - 1)]
        return np.where(a == 0, 0, out)

    def tr(self, a):
        a = np.asarray(a, dtype=np.int64) & self.trmask
        p = np.zeros_like(a)
        while a.any():
            p ^= a & 1
            a = a >> 1
        return p


def factor(m):
    out, p = [], 2
    while p * p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out


def wht(a):
    """In-place-style exact Walsh-Hadamard transform over F_2^n (numpy int64 or object)."""
    a = a.copy()
    n = len(a)
    h = 1
    while h < n:
        a = a.reshape(-1, 2, h)
        x = a[:, 0, :].copy(); y = a[:, 1, :]
        a = np.stack([x + y, x - y], axis=1).reshape(-1)
        h *= 2
    return a
