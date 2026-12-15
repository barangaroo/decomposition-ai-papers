"""Choose CRT moduli for T_n (k = 3) with buildable pieces only and minimal cost.
Pieces: boundary J_{2,3} (2 deg, 11) or J_{3,3} (3 deg, 13); points x=1, x=-1, infinity to order e<=3 (cost 1,3,5);
the 3 quadratic, 8 cubic, 18 quartic monic irreducibles (cost 3, 6, 9: Karatsuba full products of 2, 3, 4 terms)."""
import itertools

def irreducibles(d):
    out = []
    for coeffs in itertools.product(range(3), repeat=d):
        f = list(coeffs) + [1]                       # low..high, monic
        if is_irred(f): out.append(f)
    return out

def polymod(a, f):
    a = a[:]
    while len(a) >= len(f):
        c = a[-1]
        if c:
            s = len(a) - len(f)
            for i in range(len(f)): a[s + i] = (a[s + i] - c * f[i]) % 3
        a.pop()
    return a

def is_irred(f):
    d = len(f) - 1
    for e in range(1, d // 2 + 1):
        for g in itertools.product(range(3), repeat=e):
            if any(v for v in polymod(f, list(g) + [1])) is False: return False
    return True

JET = {1: 1, 2: 3, 3: 5}
QUADS, CUBS, QUARTS = irreducibles(2), irreducibles(3), irreducibles(4)
assert (len(QUADS), len(CUBS), len(QUARTS)) == (3, 8, 18)

def plan(n):
    need = 2 * (n - 3) - 1
    best = None
    for g, gc in ((2, 11), (3, 13)):
        for e1, e2, e3 in itertools.product(range(4), repeat=3):    # order 0 = point unused
            base_d = g + e1 + e2 + e3
            base_c = gc + sum(JET.get(e, 0) for e in (e1, e2, e3))
            for nq in range(4):
                for nc in range(9):
                    d0 = base_d + 2 * nq + 3 * nc
                    rest = max(0, need - d0)
                    n4 = -(-rest // 4)
                    if n4 > 18: continue
                    cost = base_c + 3 * nq + 6 * nc + 9 * n4
                    if best is None or cost < best[0]:
                        best = (cost, g, (e1, e2, e3), nq, nc, n4)
    return best

if __name__ == "__main__":
    bad = []
    for n in range(9, 61):
        c = plan(n)[0]
        f = 4 * n - 13 if n <= 24 else -(-(9 * n - 50) // 2)
        if c != f: bad.append((n, c, f))
    print("mismatches vs formula:", bad)
    print(60, plan(60)); print(10, plan(10))
