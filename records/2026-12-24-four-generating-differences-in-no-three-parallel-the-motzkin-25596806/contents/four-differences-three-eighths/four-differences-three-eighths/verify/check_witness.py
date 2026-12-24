"""Second, independently written exact check of the finite part of the 3/8 theorem.

Differences from check_three_eighths.py:
* every discarded relation basis is discarded with an explicit exact witness:
  a nonzero lattice vector of one-norm <= 3 found by Cramer's rule, a zero
  column, a minor gcd > 1, or a rational vector z with ||z||_inf < 1/4 and
  b.z = sum(b), c.z = sum(c) modulo 2 (this is a character with every step at
  distance > 3/8 from the integers, so kappa > 3/8);
* classes are keyed by the Hermite normal form of the row lattice;
* window maxima are recomputed by a memoised component recursion;
* the character lower bound is recomputed by trying every character modulo N.

Standard library only.
"""
import json
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import gcd
from pathlib import Path

if not __debug__:
    raise SystemExit("refusing to run with python -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
Q = F(1, 4)


def l1(v):
    return sum(abs(x) for x in v)


def small_vectors(r):
    out = []
    for v in product(range(-r, r + 1), repeat=4):
        if 0 < l1(v) <= r:
            out.append(v)
    return out


SMALL = small_vectors(3)


def in_lattice(v, b, c):
    """Is v = i b + j c with integers i, j?  Cramer's rule on a nonzero minor."""
    for p in range(4):
        for q in range(p + 1, 4):
            d = b[p] * c[q] - b[q] * c[p]
            if d:
                ni = v[p] * c[q] - v[q] * c[p]
                nj = b[p] * v[q] - b[q] * v[p]
                if ni % d or nj % d:
                    return False
                i, j = ni // d, nj // d
                return all(i * b[k] + j * c[k] == v[k] for k in range(4))
    raise AssertionError("rank < 2")


def witness_z(b, c):
    """Return an exact z with ||z||_inf < 1/4 and the parity congruences, or None.

    Search coset points w = (u, v) with |u| <= sum|b|/4, |v| <= sum|c|/4; for each,
    build the minimal-norm preimage on a supporting edge of the zonotope and keep
    it if its norm is < 1/4.  The returned z is re-verified by the caller."""
    cols = list(zip(b, c))
    Rb = l1(b) // 4 + 1
    Rc = l1(c) // 4 + 1
    sb, sc = sum(b) % 2, sum(c) % 2
    for u in range(-Rb, Rb + 1):
        if (u - sb) % 2:
            continue
        for v in range(-Rc, Rc + 1):
            if (v - sc) % 2:
                continue
            z = preimage(cols, (u, v))
            if z is not None and max(abs(x) for x in z) < Q:
                return z
    return None


def preimage(cols, w):
    """Exact z with sum z_j m_j = w and ||z||_inf = gauge(w) (None if w = 0 handled)."""
    if w == (0, 0):
        return [F(0)] * 4
    best = None
    for i, (x, y) in enumerate(cols):
        if not (x or y):
            continue
        # dual vector lambda = (-y, x): lambda . m_j = det(m_i, m_j)
        h = sum(abs(x * q - y * p) for p, q in cols)
        val = F(x * w[1] - y * w[0], h)
        if best is None or abs(val) > abs(best[0]):
            best = (val, i)
    g, i = abs(best[0]), best[1]
    x, y = cols[i]
    sgn = 1 if best[0] > 0 else -1
    z = [None] * 4
    rest = [w[0], w[1]]
    par = []
    for j, (p, q) in enumerate(cols):
        d = x * q - y * p
        if d:
            z[j] = g * (1 if d * sgn > 0 else -1)
            rest[0] -= z[j] * p
            rest[1] -= z[j] * q
        else:
            par.append(j)
    # rest is parallel to m_i; distribute over the parallel columns
    k = 0 if x else 1
    alpha = F(rest[k], cols[i][k])
    assert rest[0] * y == rest[1] * x
    betas = {j: F(cols[j][k], cols[i][k]) for j in par}
    tot = sum(abs(bj) for bj in betas.values())
    if tot == 0:
        return None
    tau = alpha / tot
    for j in par:
        z[j] = (1 if betas[j] > 0 else -1) * tau if betas[j] else F(0)
    for j in range(4):
        if z[j] is None:
            z[j] = F(0)
    if max(abs(t) for t in z) > g:
        return None
    assert sum(z[j] * cols[j][0] for j in range(4)) == w[0]
    assert sum(z[j] * cols[j][1] for j in range(4)) == w[1]
    return z


def hnf_key(b, c):
    best = None
    for p in permutations(range(4)):
        for s in product((1, -1), repeat=4):
            rows = [[s[i] * b[p[i]] for i in range(4)], [s[i] * c[p[i]] for i in range(4)]]
            h = hnf(rows)
            if best is None or h < best:
                best = h
    return best


def hnf(rows):
    """Row-style Hermite normal form; returns the nonzero rows (must be exactly two)."""
    a = [list(r) for r in rows]
    nr = len(a)
    r = 0
    for col in range(4):
        if r == nr:
            break
        while True:
            nz = [i for i in range(r, nr) if a[i][col]]
            if len(nz) <= 1:
                break
            i0 = min(nz, key=lambda i: abs(a[i][col]))
            for i in nz:
                if i != i0:
                    qq = a[i][col] // a[i0][col]
                    a[i] = [x - qq * y for x, y in zip(a[i], a[i0])]
        nz = [i for i in range(r, nr) if a[i][col]]
        if not nz:
            continue
        a[r], a[nz[0]] = a[nz[0]], a[r]
        if a[r][col] < 0:
            a[r] = [-x for x in a[r]]
        for i in range(r):
            qq = a[i][col] // a[r][col]
            a[i] = [x - qq * y for x, y in zip(a[i], a[r])]
        r += 1
    assert r == 2 and all(not any(a[i]) for i in range(2, nr))
    return tuple(tuple(x) for x in a[:2])


def enumerate_keys():
    keys = {}
    stats = {"pairs": 0, "not_saturated": 0, "zero_column": 0, "short": 0, "kappa_above": 0, "kept": 0}
    for k in range(4, 12):
        if k % 2 == 0 and k > 8:
            continue
        dmax = F(4) if k % 2 == 0 else F(4 * k, k - 4)
        R = int(dmax + F(k, 2))
        bs = sorted({tuple(sorted(t)) for t in product(range(k + 1), repeat=4) if sum(t) == k})
        for b in bs:
            g = 0
            for x in b:
                g = gcd(g, x)
            if g != 1:
                continue
            for c0 in range(-R, R + 1):
                for c1 in range(-(R - abs(c0)), R - abs(c0) + 1):
                    r2 = R - abs(c0) - abs(c1)
                    for c2 in range(-r2, r2 + 1):
                        r3 = r2 - abs(c2)
                        for c3 in range(-r3, r3 + 1):
                            c = (c0, c1, c2, c3)
                            stats["pairs"] += 1
                            mins = [b[p] * c[q] - b[q] * c[p] for p in range(4) for q in range(p + 1, 4)]
                            g = 0
                            for x in mins:
                                g = gcd(g, x)
                            if g != 1:
                                stats["not_saturated"] += 1
                                continue
                            if any(b[i] == 0 and c[i] == 0 for i in range(4)):
                                stats["zero_column"] += 1
                                continue
                            if any(in_lattice(v, b, c) for v in SMALL):
                                stats["short"] += 1
                                continue
                            z = witness_z(b, c)
                            if z is not None:
                                bz = sum(x * y for x, y in zip(b, z))
                                cz = sum(x * y for x, y in zip(c, z))
                                assert (bz - sum(b)) % 2 == 0 and (bz - sum(b)).denominator == 1
                                assert (cz - sum(c)) % 2 == 0 and (cz - sum(c)).denominator == 1
                                assert max(abs(x) for x in z) < Q
                                stats["kappa_above"] += 1
                                continue
                            stats["kept"] += 1
                            key = hnf_key(b, c)
                            keys.setdefault(key, (b, c))
    return keys, stats


def kernel_basis(D):
    """Kernel of n -> sum n_i D_i by searching a small box and keeping a basis of index 1."""
    # Use the plane minors: the kernel is spanned by the vectors
    # (det(D_j,D_k), -det(D_i,D_k), det(D_i,D_j), 0)-type cofactors; take two of them
    # and saturate by dividing by the gcd of their minors' content.
    vecs = []
    idx = range(4)
    for omit in idx:
        i, j, k = [t for t in idx if t != omit]
        v = [0] * 4
        v[i] = D[j][0] * D[k][1] - D[j][1] * D[k][0]
        v[j] = -(D[i][0] * D[k][1] - D[i][1] * D[k][0])
        v[k] = D[i][0] * D[j][1] - D[i][1] * D[j][0]
        vecs.append(v)
    # every relation is a rational combination of these; find the saturated lattice
    # as {n : n.D = 0} intersected with Z^4 by enumerating a box around small multiples
    best = None
    for a in vecs:
        for b in vecs:
            m = [a[p] * b[q] - a[q] * b[p] for p in range(4) for q in range(p + 1, 4)]
            if any(m):
                best = (a, b)
                break
        if best:
            break
    a, b = best
    # saturate: Λ = (Q a + Q b) ∩ Z^4. Reduce by the gcd of 2x2 minors.
    rows = hnf([a, b])
    while True:
        m = [rows[0][p] * rows[1][q] - rows[0][q] * rows[1][p] for p in range(4) for q in range(p + 1, 4)]
        g = 0
        for x in m:
            g = gcd(g, x)
        if g == 1:
            break
        found = False
        # find (s a + t b)/p integral for a prime p | g
        p = next(pp for pp in range(2, abs(g) + 1) if g % pp == 0)
        for s in range(p):
            for t in range(p):
                if (s or t) and all((s * rows[0][i] + t * rows[1][i]) % p == 0 for i in range(4)):
                    v = [(s * rows[0][i] + t * rows[1][i]) // p for i in range(4)]
                    rows = hnf([rows[0], rows[1], v])
                    found = True
                    break
            if found:
                break
        assert found
    for r in rows:
        assert all(sum(r[i] * D[i][e] for i in range(4)) == 0 for e in range(2))
    return list(rows[0]), list(rows[1])


def mwis(points, D, w):
    steps = {tuple(d) for d in D} | {(-d[0], -d[1]) for d in D}
    n = len(points)
    pos = {tuple(p): i for i, p in enumerate(points)}
    nb = [0] * n
    for i, p in enumerate(points):
        for s in steps:
            j = pos.get((p[0] + s[0], p[1] + s[1]))
            if j is not None:
                nb[i] |= 1 << j

    @lru_cache(maxsize=None)
    def best(mask):
        if not mask:
            return 0
        # split off the connected component of the lowest vertex
        low = mask & -mask
        comp = low
        frontier = low
        while frontier:
            v = frontier.bit_length() - 1
            frontier &= ~(1 << v)
            new = nb[v] & mask & ~comp
            comp |= new
            frontier |= new
        if comp != mask:
            return best(comp) + best(mask & ~comp)
        v = low.bit_length() - 1
        return max(best(mask & ~low), w[v] + best(mask & ~low & ~nb[v]))

    return best((1 << n) - 1)


def char_max(D, N):
    best = 0
    for a0 in range(N):
        for a1 in range(N):
            m = min(min((a0 * d[0] + a1 * d[1]) % N, (-(a0 * d[0] + a1 * d[1])) % N) for d in D)
            best = max(best, m)
    return F(best, N)


def main(argv):
    t0 = time.time()
    certfile = Path(argv[1]) if len(argv) > 1 else HERE / "certificates_38.jsonl"
    certs = [json.loads(line) for line in certfile.open()]
    ckeys = set()
    for rec in certs:
        D = [tuple(d) for d in rec["D"]]
        m, N = rec["m"], rec["N"]
        b, c = kernel_basis(D)
        best = mwis([tuple(p) for p in rec["points"]], D, tuple(rec["weights"]))
        assert best * N <= m * sum(rec["weights"])
        assert char_max(D, N) >= F(m, N)
        key = hnf_key(b, c)
        assert key not in ckeys
        ckeys.add(key)
    print(f"windows and characters rechecked: {len(certs)} certificates ({time.time() - t0:.1f} s)", flush=True)
    keys, stats = enumerate_keys()
    print("enumeration:", stats, flush=True)
    assert set(keys) == ckeys, (len(set(keys) - ckeys), len(ckeys - set(keys)))
    print(f"OK: {len(keys)} classes, each with a certificate; every discarded basis has an exact witness")


if __name__ == "__main__":
    main(sys.argv)
