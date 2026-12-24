"""Stress tests (writing standard 13): independent recomputation, boundary cases, mutations, -O refusal."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import itertools, os, subprocess, sys, time
from fractions import Fraction as Fr
import formulas as F

t0 = time.time()
HEX = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
SQ = [(1, 0), (-1, 0), (0, 1), (0, -1)]


def grow(nbrs, N):
    """All fixed animals up to N cells by adding one cell at a time to translation-normalised sets."""
    def norm(s):
        mx = min(x for x, y in s); my = min(y for x, y in s)
        return frozenset((x - mx, y - my) for x, y in s)
    level = {frozenset([(0, 0)])}
    out = {1: level}
    for n in range(2, N + 1):
        nxt = set()
        for s in level:
            for (x, y) in s:
                for dx, dy in nbrs:
                    c = (x + dx, y + dy)
                    if c not in s:
                        nxt.add(norm(s | {c}))
        out[n] = level = nxt
    return out


def site(s, nbrs):
    return len({(x + dx, y + dy) for x, y in s for dx, dy in nbrs} - s)


def bonds(s, nbrs):
    return sum(1 for x, y in s for dx, dy in nbrs if (x + dx, y + dy) in s) // 2


# [1] independent recomputation with a different enumeration (set growth, not Redelmeier)
HN, SN = 9, 10
hex_shapes, sq_shapes = grow(HEX, HN), grow(SQ, SN)
assert [len(hex_shapes[n]) for n in range(1, HN + 1)] == [1, 3, 11, 44, 186, 814, 3652, 16689, 77359]
assert [len(sq_shapes[n]) for n in range(1, SN + 1)] == [1, 2, 6, 19, 63, 216, 760, 2725, 9910, 36446]
obs_hex, obs_sq, obs_sq_edge = {}, {}, {}
for n in range(1, HN + 1):
    per = [site(s, HEX) for s in hex_shapes[n]]
    m = min(per)
    assert m == F.hex_p(n) + 3
    obs_hex[n] = per.count(m)
    mins = {s for s in hex_shapes[n] if site(s, HEX) == m}
    bmax = max(bonds(s, HEX) for s in hex_shapes[n])
    assert mins == {s for s in hex_shapes[n] if bonds(s, HEX) == bmax}   # Proposition 2
    assert obs_hex[n] == F.hex_count(n)
for n in range(1, SN + 1):
    per = [site(s, SQ) for s in sq_shapes[n]]
    m = min(per)
    assert m == (4 if n == 1 else F.square_p(n) + 2)
    obs_sq[n] = per.count(m)
    bmax = max(bonds(s, SQ) for s in sq_shapes[n])
    obs_sq_edge[n] = {s for s in sq_shapes[n] if bonds(s, SQ) == bmax}
    assert obs_sq[n] == F.square_count(n)
print(f"[1] set-growth recount: site-perimeter minimizers agree with Theorems 1 and 3 for hexagonal n<={HN}, "
      f"square n<={SN}; hexagonal site minimizers = adjacency maximizers")

# corner factors: direct enumeration of order ideals
M = 14
def lin(c):
    return (c[0] + c[1], c[0])

def make(e):
    cells = sorted([(i, j) for i in range(2 * M + 2) for j in range(2 * M + 2) if (i + j) % 2 == e and i + j <= 2 * M + 1], key=lin)
    cs = set(cells)
    def pred(c):
        i, j = c
        return [q for q in ((i - 2, j), (i, j - 2), (i - 1, j - 1)) if q in cs]
    keyed = [(lin(c), c) for c in cells]
    counts = [0] * (M + 1)
    def rec(ideal, last):
        counts[len(ideal)] += 1
        if len(ideal) == M:
            return
        for k, c in keyed:
            if k <= last or c in ideal:
                continue
            if all(q in ideal for q in pred(c)):
                ideal.add(c); rec(ideal, k); ideal.discard(c)
    rec(set(), (-1, -1))
    return counts

# an ideal listed in increasing linear-extension order is generated once: each prefix is an ideal
c0, c1 = make(0), make(1)
F0, F1 = F.square_factors(M)
assert c0 == F0[:M + 1], (c0, F0[:M + 1])
assert c1 == F1[:M + 1], (c1, F1[:M + 1])
print(f"[1] checkerboard corner ideals counted directly agree with F0 and F1 up to size {M}: "
      f"{c0[:8]}..., {c1[:8]}...")

# independent coefficients: Euler pentagonal recurrence for P, and Euler transforms of the eta quotients
def euler_transform(a, K):
    """prod_n (1-q^n)^(-a(n)) via the standard Euler-transform recurrence, a given as a function."""
    c = [0] * (K + 1)
    for n in range(1, K + 1):
        c[n] = sum(d * a(d) for d in range(1, n + 1) if n % d == 0)
    b = [1] + [0] * K
    for n in range(1, K + 1):
        b[n] = sum(c[k] * b[n - k] for k in range(1, n + 1)) // n
    return b
KC = 60
pent = [1] + [0] * KC
for n in range(1, KC + 1):
    k, tot = 1, 0
    while True:
        g1, g2 = k * (3 * k - 1) // 2, k * (3 * k + 1) // 2
        if g1 > n:
            break
        sgn = 1 if k % 2 else -1
        tot += sgn * pent[n - g1]
        if g2 <= n:
            tot += sgn * pent[n - g2]
        k += 1
    pent[n] = tot
assert pent == F.P(KC)
six = euler_transform(lambda d: 6, KC)
assert six == F.hex_series(KC)
F0e = euler_transform(lambda d: 1 + (d % 2 == 0) + (d % 3 == 0) + (d % 12 == 0) - (d % 4 == 0) - 2 * (d % 6 == 0), KC)
F1e = euler_transform(lambda d: 2 + (d % 4 == 0) + (d % 6 == 0) - 2 * (d % 2 == 0) - (d % 12 == 0), KC)
G0, G1 = F.square_factors(KC)
assert F0e == G0 and F1e == G1
print(f"[1] coefficients recomputed independently to q^{KC}: P by the pentagonal recurrence, P^6 and the eta quotients "
      f"F0 = eta(q^4)eta(q^6)^2/(eta(q)eta(q^2)eta(q^3)eta(q^12)), F1 = eta(q^2)^2eta(q^12)/(eta(q)^2eta(q^4)eta(q^6)) by Euler transforms")

# [2] boundary and excluded cases
I3 = frozenset([(0, 0), (1, 0), (2, 0)]); L3 = frozenset([(0, 0), (1, 0), (0, 1)])
assert (site(I3, SQ), site(L3, SQ)) == (8, 7) and 4 * 3 - 2 * bonds(I3, SQ) == 4 * 3 - 2 * bonds(L3, SQ) == 8
diff = [n for n in range(3, SN + 1) if obs_sq_edge[n] != {s for s in sq_shapes[n] if site(s, SQ) == F.square_p(n) + 2}]
assert diff and diff[0] == 3          # square: site and edge minimizers differ from n=3 on
for j in range(0, 12):                # regular hexagons: unique minimizer, deficit zero
    n = 1 + 3 * j * (j + 1)
    assert F.hex_count(n) == 1, n
for r in range(0, 12):                # square diamonds |x|+|y|<=r
    assert F.square_count(2 * r * r + 2 * r + 1) == 1
assert (F.square_count(2), F.square_count(8)) == (2, 4)   # inflation 2 -> 8 is not onto
small_exceptions = [n for n in range(1, 40) if F.square_count(n) != F.square_count(n + F.square_p(n) + 2)
                    and F.square_p(n + F.square_p(n) + 2) == F.square_p(n) + 4]
assert small_exceptions == [2], small_exceptions
hex_exc = [n for n in range(1, 60) if F.hex_count(n) != F.hex_count(n + F.hex_p(n) + 3)
           and F.hex_p(n + F.hex_p(n) + 3) == F.hex_p(n) + 6]
assert hex_exc == [], hex_exc
print("[2] boundary cases: triomino site perimeters 8/7 (edge 8/8); square site and edge minimizers differ "
      "first at n=3; regular hexagons and diamonds counted once; inflation fails to be onto only at square n=2")

# [3] mutations: each altered formula must disagree with the independent recount above
def hex_mut(n, colours=6, pshift=0, zhalf=True):
    p = F.ceil_sqrt(12 * n - 3) + pshift
    H = Fr(p * p + 3, 12) - n
    tot = 0
    b = F.pw(F.P(40), colours, 40)
    for iu in range(-8, 9):
        u = iu - Fr(p, 3) + p // 3
        for iv in range(-8, 9):
            v = iv - Fr(p, 3) + p // 3
            for iz in range(-8, 9):
                z = iz + (Fr(p - 1, 2) if zhalf else 0)
                s = H - (u * u + u * v + v * v + z * z)
                if s >= 0 and s.denominator == 1:
                    tot += b[int(s)]
    return tot

def sq_mut(n, swap=False, allF0=False, drop_eps1=False):
    if n == 1:
        return 1
    K = 40
    F0m, F1m = F.square_factors(K)
    tot = 0
    for (W, Hs, eps, k, c) in F.square_rectangles(n):
        if drop_eps1 and eps == 1:
            continue
        if swap:
            c = 4 - c
        if allF0:
            c = 4
        tot += F.mul(F.pw(F0m, c, K), F.pw(F1m, 4 - c, K), K)[k]
    return tot

assert all(hex_mut(n) == obs_hex[n] for n in range(1, HN + 1))       # unmutated reference agrees
assert all(sq_mut(n) == obs_sq[n] for n in range(1, SN + 1))
muts = [
    ("M1 five colours instead of six", lambda: [hex_mut(n, colours=5) for n in range(1, HN + 1)], obs_hex),
    ("M2 perimeter parameter p+1", lambda: [hex_mut(n, pshift=1) for n in range(1, HN + 1)], obs_hex),
    ("M3 integral instead of half-integral z", lambda: [hex_mut(n, zhalf=False) for n in range(1, HN + 1)], obs_hex),
    ("M4 corner types exchanged", lambda: [sq_mut(n, swap=True) for n in range(1, SN + 1)], obs_sq),
    ("M5 every corner allowed", lambda: [sq_mut(n, allF0=True) for n in range(1, SN + 1)], obs_sq),
    ("M6 parity eps=1 dropped", lambda: [sq_mut(n, drop_eps1=True) for n in range(1, SN + 1)], obs_sq),
    ("M7 edge-perimeter minimizers in place of site", lambda: [len(obs_sq_edge[n]) for n in range(1, SN + 1)], obs_sq),
]
def coeffs_agree():
    """The independent recomputation above, rerun against whatever formulas.py currently provides."""
    return F.hex_series(KC) == six and F.square_factors(KC) == (F0e, F1e)
assert coeffs_agree()
def patched(attr, replacement):
    """Run coeffs_agree() with formulas.<attr> replaced in memory, then restore it."""
    orig = getattr(F, attr)
    setattr(F, attr, replacement(orig))
    try:
        return coeffs_agree()
    finally:
        setattr(F, attr, orig)
def bump_q5(orig):
    def g(K):
        b = orig(K); b[5] += 1; return b
    return g
def f1_with_b5(orig):
    def g(K):
        F0x, _ = orig(K); b1 = F.B(K)
        return F0x, F.mul(F.mul(F.P(K, 4), F.mul(b1, b1, K), K), F.B(K, 5), K)
    return g
muts += [
    ("M8 formulas.hex_series patched: [q^5]P^6 increased by one", lambda: patched("hex_series", bump_q5), None),
    ("M9 formulas.square_factors patched: B(q^6) replaced by B(q^5) in F1", lambda: patched("square_factors", f1_with_b5), None),
]
rejected = 0
for name, f, ref in muts:
    if ref is None:
        if f() is False:
            rejected += 1
        else:
            print("NOT REJECTED:", name)
        continue
    vals = f()
    if vals != [ref[n] for n in range(1, len(vals) + 1)]:
        rejected += 1
    else:
        print("NOT REJECTED:", name)
assert rejected == len(muts)
print(f"[3] mutations: {rejected}/{len(muts)} corruptions rejected: " + "; ".join(m[0] for m in muts))

# [4] python -O refusal
here = os.path.dirname(os.path.abspath(__file__))
refused = 0
for script in ("formulas.py", "counts.py", "census.py", "cuts.py", "asymptotics.py", "stress.py"):
    r = subprocess.run([sys.executable, "-O", "-B", "-I", os.path.join(here, script)], capture_output=True, text=True)
    if r.returncode != 0 and "Verification requires assertions" in r.stderr:
        refused += 1
assert refused == 6
print("[4] python -O refused by all 6 scripts")
print(f"stress time {time.time() - t0:.1f} s")
print("ALL STRESS CHECKS SUCCEEDED")
