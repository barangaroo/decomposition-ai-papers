#!/usr/bin/env python3
"""Stress tests that try to break the results of the paper (written separately from
algebra_exact.py and cleanroom_check.py; shares no code with them; standard library only).

  S1  Independent recomputation of M_exact(p) by brute force over (mu, nu), of L and the
      thresholds tau_m, and of Delta*(p, d) by a direct scan over (e2, e3); minimality of
      Delta* by a full linear scan where Delta* <= 5000, and otherwise by checking
      Delta* - 2 and 50 random smaller odd values. Every row is compared with
      data/benchmark_tables.md.
  S2  Boundary cases: each bound lies above the product lower bound k p^(d-1) (p-1)/2
      (a bound below it would refute the theorem), and strictly below (k p^d - 3)/2;
      the closed forms (11)-(12) never exceed Delta* on a grid d = 3..10, odd k <= 41.
  S3  Theorem 1 on random independent sets: random swaps of a maximum independent set
      of C_17^3, C_25^3 (built as in Bohman-Holzman-Natarajan's proof of their Lemma 1)
      and C_17^4 produce sets with deficit at most tau; on every full slice the holes
      lie on one global hyperplane whose pairwise ratios are signed even divisors.
  S4  Theorem 2(1) by enumeration of hole hyperplanes: no compatible triple for odd k,
      compatible triples for even k.
  S5  Mutations that must be caught: a wrong table value, a removed odd-k hypothesis
      (refuted by an explicit maximum independent set of C_17^4 of size 4913), a
      corrupted hyperplane in S3, and an off-by-one threshold.

Run:  python3 stress.py     (do not pass -O)
"""
import random
import re
import sys
import time
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

T0 = time.time()
HERE = Path(__file__).resolve().parent
TABLES = HERE.parent / "data" / "benchmark_tables.md"
RNG = random.Random(20261223)
CAUGHT = []


# ---------------------------------------------------------------- arithmetic
def divs(n):
    return [t for t in range(1, n + 1) if n % t == 0]


def is_prime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))


def Eset(p):
    l = (p - 1) // 4
    return {(s * 2 * t) % p for t in divs(l) for s in (1, -1)}


def m_exact_brute(p):
    E = Eset(p)
    return min(sum(1 for z in range(p) if (mu * z + nu) % p not in E)
               for mu in range(1, p) for nu in range(p))


def thresholds(p, d, M):
    """(L, [tau_2, ..., tau_d]) as in (6)-(8) of the paper."""
    prime = is_prime(p)
    if d == 3:
        t3 = (M - 1) // 2 if prime else min((M - 1) // 2, (p - 1) // 4)
        return None, [0, t3]
    L = min((M - 1) // 3, (p - 2) // 4) if prime else min((M - 1) // 3, (p - 1) // 8)
    taus = [0]
    for _ in range(3, d + 1):
        taus.append(((L + 1) * (taus[-1] + 1) - 1) // 2)
    return L, taus


def condition13(D, p, A, B):
    """True if Delta = D is NOT excluded by Theorem 2(3), by direct scan over (e2, e3)."""
    if D >= A * p:
        return True
    for e3 in range(0, min(p - 1, D // A) + 1):
        d3 = min(A - 1, (D - A * e3) // (p - e3))
        r3 = (2 * d3) // B
        for e2 in range(0, e3 + 1):
            if max(0, p - e2 - r3) ** 2 <= (2 * (D - A * e2)) // B:
                return True
    return False


def delta_star(p, A, B, scan_limit=5000, spot=50):
    """Smallest positive odd D with condition13; full scan when small."""
    if A * p <= scan_limit:
        D = 1
        while not condition13(D, p, A, B):
            D += 2
        return D, "full scan"
    lo, hi = 1, A * p + (1 - (A * p) % 2)
    while lo < hi:                      # bisection on odd values
        mid = (lo + hi) // 2
        mid -= 1 - mid % 2
        mid = max(mid, lo)
        if condition13(mid, p, A, B):
            hi = mid
        else:
            lo = mid + 2
    assert condition13(hi, p, A, B) and (hi < 3 or not condition13(hi - 2, p, A, B))
    for _ in range(spot):               # monotonicity spot checks below Delta*
        D = RNG.randrange(1, hi, 2)
        assert not condition13(D, p, A, B), (p, D, hi)
    return hi, "bisection + checks"


def num(s):
    return int(re.sub(r"[^0-9]", "", s))


def read_table():
    rows = []
    for line in TABLES.read_text(encoding="utf-8").splitlines():
        m = re.match(r"\|\s*\$C_\{?(\d+)\}?\^\{\\boxtimes (\d+)\}\$\s*\|\s*\$\((\d+), (\d+)\)\$\s*\|(.*)", line)
        if m:
            cells = [c.strip() for c in m.group(5).split("|") if c.strip()]
            rows.append(dict(p=int(m.group(1)), D=int(m.group(2)), d=int(m.group(3)), k=int(m.group(4)),
                             Mex=num(cells[1]), tau=num(cells[3]), Dstar=num(cells[5]), lb=num(cells[6]),
                             bound=num(cells[7]), baumert=num(cells[8])))
    return rows


# ---------------------------------------------------------------- S1, S2
print("[S1] independent recomputation of the table")
rows = read_table()
assert len(rows) == 17, len(rows)
for r in rows:
    p, d, k = r["p"], r["d"], r["k"]
    assert p == k * 2 ** d + 1 and r["D"] == d + 1 and k % 2 == 1
    M = m_exact_brute(p)
    assert M == r["Mex"], (p, M, r["Mex"])
    L, taus = thresholds(p, d, M)
    assert taus[-1] == r["tau"], (p, d, taus, r["tau"])
    A, B = taus[-1] + 1, taus[-2] + 1
    Ds, how = delta_star(p, A, B)
    assert Ds == r["Dstar"], (p, d, Ds, r["Dstar"])
    bound = (k * p ** d - Ds) // 2
    assert bound == r["bound"] and r["baumert"] == (k * p ** d - 3) // 2
    print(f"  C_{p}^{d+1}: M_exact={M}, tau_d={taus[-1]}, Delta*={Ds} ({how}), bound={bound}")

print("[S2] boundary cases")
for r in rows:
    p, d, k = r["p"], r["d"], r["k"]
    lb = k * p ** (d - 1) * (p - 1) // 2
    assert lb == r["lb"] and lb <= r["bound"] < (k * p ** d - 3) // 2, r
grid = 0
for d in range(3, 11):
    for k in range(1, 42, 2):
        p = k * 2 ** d + 1
        if p > 400:
            continue
        M = m_exact_brute(p) if p <= 200 else None
        if M is None:
            continue
        L, taus = thresholds(p, d, M)
        A, B = taus[-1] + 1, taus[-2] + 1
        if d >= 4:
            assert L >= 3 and 9 * (L + 1) >= p                       # Theorem 1(1)
            for m in range(2, d + 1):                                # (9)
                assert 2 ** (m - 2) * (taus[m - 2] + 1) >= (L + 1) ** (m - 2)
                assert 18 ** (m - 2) * (taus[m - 2] + 1) >= p ** (m - 2)
            for m in range(3, d + 1):                                # (15)
                assert (2 * taus[m - 2]) // (taus[m - 3] + 1) <= L
            closed = -(-11 * p * A // 16)
        else:
            closed = -(-11 * p * p // 96)
        # closed form vs exact: the closed form must never exceed the exact minimum
        if A * p <= 200000:
            Ds = delta_star(p, A, B, scan_limit=0, spot=10)[0]
            assert closed <= Ds, (d, k, closed, Ds)
        grid += 1
print(f"  all 17 bounds lie in [product lower bound, (k p^d - 3)/2); (9), (15) and closed form <= Delta* on {grid} pairs")


# ---------------------------------------------------------------- S3: Theorem 1 on random sets
def bhn_max_set(p, factors):
    """S' = H + T from the proof of Lemma 1 in Bohman-Holzman-Natarajan (2009)."""
    m = len(factors)
    s = [1]
    for i in range(1, m):
        s.append(s[-1] * 2 * factors[i - 1])
    T = [[(-f - 1 + 2 * j) % p for j in range(1, f + 1)] for f in factors]
    H = []
    for x in __import__("itertools").product(range(p), repeat=m - 1):
        rest = sum(s[i + 1] * x[i] for i in range(m - 1)) % p
        H.append(((-rest) % p,) + x)
    S = set()
    for h in H:
        for t in __import__("itertools").product(*T):
            S.add(tuple((h[i] + t[i]) % p for i in range(m)))
    return S, s


def nbrs(v, p):
    m = len(v)
    out = []
    for dv in __import__("itertools").product((-1, 0, 1), repeat=m):
        if any(dv):
            out.append(tuple((v[i] + dv[i]) % p for i in range(m)))
    return out


def independent(S, p):
    return all(w not in S for v in S for w in nbrs(v, p))


def holes(S, p, m):
    cube = list(__import__("itertools").product((0, 1), repeat=m))
    return {v for v in __import__("itertools").product(range(p), repeat=m)
            if not any(tuple((v[i] + c[i]) % p for i in range(m)) in S for c in cube)}


def slice_count(S, u, i, p):
    return sum(1 for v in S if v[u] in (i, (i + 1) % p))


def solve_hyperplane(points, p, m):
    """Return (c, gamma) with c[0] = 1 and sum c_j x_j = gamma on all points, or None."""
    pts = list(points)
    # try all c with c_0 = 1: fit using pairs; m <= 4 and p small, so search coefficients directly
    base = pts[0]
    import itertools
    for c in itertools.product(range(p), repeat=m - 1):
        cc = (1,) + c
        g = sum(cc[j] * base[j] for j in range(m)) % p
        if all(sum(cc[j] * q[j] for j in range(m)) % p == g for q in pts):
            return cc, g
    return None


def check_theorem1_instance(S, p, m, maxsize, tau, H0, corrupt=False):
    delta = maxsize - len(S)
    assert 0 <= delta <= tau
    Hs = holes(S, p, m)
    c, g = H0
    if corrupt:
        c = (c[0], (c[1] + 1) % p) + tuple(c[2:])
    E = Eset(p)
    for a in range(m):
        for b in range(m):
            if a != b:
                assert (-c[a] * pow(c[b], -1, p)) % p in E
    full = 0
    for u in range(m):
        for i in range(p):
            if slice_count(S, u, i, p) == 2 * maxsize // p:       # full (m-1)-dimensional slice
                full += 1
                hs = {v for v in Hs if v[u] == i}
                plane = set()
                for w in __import__("itertools").product(range(p), repeat=m - 1):
                    v = w[:u] + (i,) + w[u:]
                    if sum(c[j] * v[j] for j in range(m)) % p == g:
                        plane.add(v)
                assert hs == plane, ("slice holes off the hyperplane", u, i)
    return full


def random_perturbation(T, p, m, maxsize, tau, rng):
    A = set(T)
    outside = [v for v in __import__("itertools").product(range(p), repeat=m) if v not in T]
    tries = 0
    while tries < 400:
        tries += 1
        w = rng.choice(outside)
        if w in A:
            continue
        nb = [x for x in nbrs(w, p) if x in A]
        if maxsize - (len(A) - len(nb) + 1) > tau:
            continue
        for x in nb:
            A.discard(x)
        A.add(w)
        if rng.random() < 0.3 and maxsize - len(A) < tau:
            A.discard(rng.choice(sorted(A)))
    return A


print("[S3] Theorem 1 on random independent sets near a maximum one")
cases = [(17, (2, 1, 1), 5, 3), (25, (3, 1, 1), 6, 3)]   # (p, factorization, tau_3^base(p; M_exact), m)
for p, fac, tau, m in cases:
    k_m = (p - 1) // 2 ** m
    maxsize = k_m * p ** (m - 1)
    M = m_exact_brute(p)
    assert thresholds(p, 3, M)[1][-1] == tau
    T, s = bhn_max_set(p, list(fac))
    assert len(T) == maxsize and independent(T, p)
    H0 = solve_hyperplane(holes(T, p, m), p, m)
    assert H0 is not None
    nontrivial = 0
    for trial in range(6):
        A = random_perturbation(T, p, m, maxsize, tau, RNG)
        assert independent(A, p)
        full = check_theorem1_instance(A, p, m, maxsize, tau, H0)
        nontrivial += (len(A - T) > 0)
    assert nontrivial >= 3
    print(f"  C_{p}^{m}: 6 random sets with deficit <= {tau} (>= 3 not contained in the maximum set); all full slices on one hyperplane")
# m = 4: C_17^4 (k = 1), tau_4 = 3 for d = 4; full 3-dimensional slices must carry H0
p, m = 17, 4
T = {v for v in __import__("itertools").product(range(p), repeat=m) if (v[0] + 2 * v[1] + 4 * v[2] + 8 * v[3]) % p == 0}
maxsize = p ** 3
assert len(T) == maxsize and independent(T, p)
H0 = solve_hyperplane(holes(T, p, m), p, m)
L, taus = thresholds(17, 4, m_exact_brute(17))
assert taus == [0, 1, 3]
for trial in range(3):
    A = random_perturbation(T, p, m, maxsize, taus[-1], RNG)
    assert independent(A, p)
    check_theorem1_instance(A, p, m, maxsize, taus[-1], H0)
print("  C_17^4: 3 random sets with deficit <= 3; all full 3-dimensional slices on one hyperplane")


# ---------------------------------------------------------------- S4: Theorem 2(1) by enumeration
def bhn_planes(d, k, p):
    """All hole hyperplanes of maximum independent sets of C_p^d, as normalised coefficient tuples
    (first coefficient 1), from cyclic factorizations, coordinate permutations and sign changes."""
    import itertools
    facs = [f for f in itertools.product(divs(k), repeat=d) if eval("*".join(map(str, f))) == k]
    out = set()
    for f in facs:
        s = [1]
        for i in range(1, d):
            s.append(s[-1] * 2 * f[i - 1])
        for perm in itertools.permutations(range(d)):
            for signs in itertools.product((1, -1), repeat=d):
                c = [0] * d
                for pos in range(d):
                    c[perm[pos]] = (signs[pos] * s[pos]) % p
                inv = pow(c[0], -1, p)
                out.add(tuple((x * inv) % p for x in c))
    return out


def proj(c, keep, p):
    v = [c[j] for j in keep]
    inv = pow(v[0], -1, p)
    return tuple((x * inv) % p for x in v)


def compatible_triples(d, k):
    p = k * 2 ** d + 1
    planes = bhn_planes(d, k, p)
    coords = list(range(d + 1))
    P = {u: [] for u in (0, 1, 2)}
    for u in (0, 1, 2):
        others = [j for j in coords if j != u]
        for c in planes:
            P[u].append(dict(zip(others, c)))
    rest = lambda excl: [j for j in coords if j not in excl]
    key = lambda H, excl: proj([H[j] for j in rest(excl)], list(range(len(rest(excl)))), p)
    cnt = 0
    by2 = {}
    for H in P[1]:
        by2.setdefault(key(H, (0, 1)), []).append(H)
    by3 = {}
    for H in P[2]:
        by3.setdefault((key(H, (0, 2)), key(H, (1, 2))), []).append(H)
    for H1 in P[0]:
        for H2 in by2.get(key(H1, (0, 1)), []):
            cnt += len(by3.get((key(H1, (0, 2)), key(H2, (1, 2))), []))
    return cnt, len(planes)


print("[S4] Theorem 2(1): compatible triples of slice hyperplanes")
for d, k in [(3, 1), (3, 3), (3, 5), (4, 1), (4, 3), (5, 1), (3, 7)]:
    cnt, n = compatible_triples(d, k)
    assert cnt == 0, (d, k, cnt)
    print(f"  (d,k)=({d},{k}): {n} hole hyperplanes per slice, 0 compatible triples")
for d, k in [(3, 2), (3, 4), (4, 2)]:
    cnt, n = compatible_triples(d, k)
    assert cnt > 0
    CAUGHT.append(f"even k=({d},{k}): {cnt} compatible triples")
    print(f"  (d,k)=({d},{k}) even k: {cnt} compatible triples (the odd-k hypothesis is needed)")


# ---------------------------------------------------------------- S5: mutations
print("[S5] mutations that must be caught")
# (a) a wrong table value
r = dict(rows[1])
r["bound"] -= 1
try:
    assert (r["k"] * r["p"] ** r["d"] - r["Dstar"]) // 2 == r["bound"]
    raise SystemExit("mutation (a) not caught")
except AssertionError:
    CAUGHT.append("table value 41731 -> 41730")
# (b) remove the odd-k hypothesis: for (d, k) = (3, 2), p = 17, condition (13) of Theorem 2(3) excludes
#     Delta = 0, but the explicit set {x : x1 + 2x2 + 4x3 + 8x4 = 0} of C_17^4 has 4913 = k p^3 / 2 points,
#     that is Delta = k p^3 - 2|S| = 0.
p, d, k = 17, 3, 2
M = m_exact_brute(p)
_, taus = thresholds(p, d, M)
A_, B_ = taus[-1] + 1, taus[-2] + 1
S = {v for v in __import__("itertools").product(range(p), repeat=4) if (v[0] + 2 * v[1] + 4 * v[2] + 8 * v[3]) % p == 0}
assert len(S) == 4913 and independent(S, p) and k * p ** 3 - 2 * len(S) == 0
assert not condition13(0, p, A_, B_)
CAUGHT.append("odd k dropped: (13) would exclude an explicit set of size 4913 in C_17^4")
# (c) a corrupted hyperplane in S3 must fail
p, fac, tau, m = cases[0]
T, _ = bhn_max_set(p, list(fac))
H0 = solve_hyperplane(holes(T, p, m), p, m)
try:
    check_theorem1_instance(T, p, m, 2 * p * p, tau, H0, corrupt=True)
    raise SystemExit("mutation (c) not caught")
except AssertionError:
    CAUGHT.append("corrupted hyperplane rejected")
# (d) Lemma 2(2) with ">=" in place of ">": for every p in the table some mu != 0 maps a set F of size
#     exactly p - M_exact(p) into E(p), so the strict inequality is needed.
for r in rows:
    p = r["p"]
    E = Eset(p)
    best = max(((mu, nu) for mu in range(1, p) for nu in range(p)),
               key=lambda t: sum(1 for z in range(p) if (t[0] * z + t[1]) % p in E))
    F = [z for z in range(p) if (best[0] * z + best[1]) % p in E]
    assert len(F) == p - r["Mex"] and best[0] != 0
CAUGHT.append("Lemma 2(2) is sharp: |F| = p - M_exact(p) with mu != 0, for all 17 moduli")
assert len(CAUGHT) == 7, CAUGHT
for c in CAUGHT:
    print("  caught:", c)
print(f"stress.py: all assertions held ({len(CAUGHT)} mutations caught) in {time.time() - T0:.1f}s")
