"""Exact check of the finite part of the 3/8 theorem.

1. Enumerate a superset of all relation lattices that can have kappa <= 3/8
   and no relation of length <= 3 and no zero column (Section 3 of the paper):
   b a nonnegative sorted primitive vector of length k, k in {4,...,12},
   k <= 8 if k is even, and c any integer vector of one-norm at most R_k.
2. Keep the saturated lattices with rho >= 1/4 (kappa <= 3/8), no zero
   column and shortest relation length >= 4; reduce them to classes under
   signed permutations of coordinates.
3. Read the certificate file: for every window, recompute its relation
   lattice, kappa exactly, the character, and the maximum independent weight
   with a branch and bound written here; assert max weight * N <= m * total.
4. Assert that every enumerated class has a certificate and conversely.

Standard library only. Exit code 0 means every assertion held.
"""
import json
import sys
import time
from fractions import Fraction as F
from math import gcd
from pathlib import Path

from motzkin38 import canonical, gcd_all, kernel, minors, rho, shortest

HERE = Path(__file__).resolve().parent
QUARTER = F(1, 4)


def ball(r, d=4):
    if d == 0:
        yield ()
        return
    for a in range(-r, r + 1):
        for t in ball(r - abs(a), d - 1):
            yield (a,) + t


def sorted_parts(k, lo=0, d=4):
    if d == 1:
        if k >= lo:
            yield (k,)
        return
    for a in range(lo, k // d + 1):
        for t in sorted_parts(k - a, a, d - 1):
            yield (a,) + t


def radius(k):
    """R_k = floor(d_max + k/2) with d_max from 1/4 <= (k mod 2)/k + 1/d."""
    dmax = F(4) if k % 2 == 0 else F(4 * k, k - 4)
    return int(dmax + F(k, 2))


def enumerate_classes(log):
    classes = {}
    tested = 0
    for k in range(4, 13):
        if k % 2 == 0 and k > 8:
            continue
        R = radius(k)
        for b in sorted_parts(k):
            if gcd_all(b) != 1:
                continue
            for c in ball(R):
                tested += 1
                m = minors(b, c)
                if gcd_all(m) != 1:
                    continue  # not saturated, or rank < 2
                if any(b[i] == 0 and c[i] == 0 for i in range(4)):
                    continue  # zero column: three parallel steps
                r = rho(b, c, below=QUARTER)
                if r is not None and r < QUARTER:
                    continue  # kappa > 3/8
                if shortest(b, c) < 4:
                    continue  # relation of length <= 3: triangle theorem
                key = canonical(b, c)
                if key not in classes:
                    classes[key] = (tuple(b), tuple(c))
        log(f"k={k} R={R} cumulative pairs={tested} classes={len(classes)}")
    return classes, tested


def adjacency(points, D):
    steps = {tuple(d) for d in D} | {(-d[0], -d[1]) for d in D}
    idx = {tuple(p): i for i, p in enumerate(points)}
    assert len(idx) == len(points), "repeated point"
    adj = [0] * len(points)
    for i, p in enumerate(points):
        for s in steps:
            j = idx.get((p[0] + s[0], p[1] + s[1]))
            if j is not None:
                adj[i] |= 1 << j
    for i in range(len(points)):
        assert not adj[i] >> i & 1
    return adj


def max_weight_independent(adj, w):
    """Exact maximum weight of an independent set (bitmask branch and bound).

    The bound is a greedy partition of the remaining vertices into cliques of
    size at most two (an edge contributes the larger weight)."""
    n = len(w)
    order = sorted(range(n), key=lambda i: -w[i])
    best = [0]

    def bound(mask):
        tot = 0
        rest = mask
        for i in order:
            if not rest >> i & 1:
                continue
            rest &= ~(1 << i)
            nb = adj[i] & rest
            if nb:
                j = next(j for j in order if nb >> j & 1)  # heaviest neighbour
                rest &= ~(1 << j)
            tot += w[i]
        return tot

    def rec(mask, acc):
        if acc > best[0]:
            best[0] = acc
        if not mask:
            return
        if acc + bound(mask) <= best[0]:
            return
        # branch on the remaining vertex of largest degree inside mask
        v = max((i for i in range(n) if mask >> i & 1), key=lambda i: (bin(adj[i] & mask).count("1"), w[i]))
        rec(mask & ~(1 << v) & ~adj[v], acc + w[v])
        rec(mask & ~(1 << v), acc)

    rec((1 << n) - 1, 0)
    return best[0]


def check_certificate(rec):
    D = [tuple(d) for d in rec["D"]]
    m, N, a = rec["m"], rec["N"], rec["coeff"]
    assert len(D) == 4 and all(d != (0, 0) for d in D)
    b, c = kernel(D)
    kap = (1 - rho(b, c)) / 2
    assert kap == F(m, N), (D, kap, m, N)
    # the character x -> a.x / N is onto Z/N and puts every step in [m, N-m]
    assert gcd(gcd(a[0], a[1]), N) == 1
    for d in D:
        r = (a[0] * d[0] + a[1] * d[1]) % N
        assert m <= r <= N - m, (D, d, r)
    pts = [tuple(p) for p in rec["points"]]
    wts = rec["weights"]
    assert len(pts) == len(wts) and all(isinstance(x, int) and x > 0 for x in wts)
    best = max_weight_independent(adjacency(pts, D), wts)
    assert best * N <= m * sum(wts), (D, best, sum(wts))
    return canonical(b, c), kap


def main(argv):
    certfile = Path(argv[1]) if len(argv) > 1 else HERE / "certificates_38.jsonl"
    log = lambda s: print(s, flush=True)
    t0 = time.time()
    certs = [json.loads(line) for line in certfile.open()]
    ckeys = {}
    for rec in certs:
        key, kap = check_certificate(rec)
        assert key not in ckeys, "two certificates for one class"
        ckeys[key] = kap
    log(f"certificates checked: {len(certs)} windows, all bounds exact ({time.time() - t0:.1f} s)")
    classes, tested = enumerate_classes(log)
    missing = [classes[k] for k in classes if k not in ckeys]
    extra = [k for k in ckeys if k not in classes]
    assert not missing, f"classes without certificate: {missing[:5]}"
    assert not extra, f"certificates outside the enumeration: {extra[:5]}"
    hist = {}
    for k in classes:
        hist[ckeys[k]] = hist.get(ckeys[k], 0) + 1
    log(f"pairs tested {tested}; classes {len(classes)}; every class has a certificate")
    for v in sorted(hist):
        log(f"  kappa = {v}: {hist[v]} classes")
    log(f"OK: {len(classes)} classes from {tested} pairs, each matched by a certificate with an exact window bound")


if __name__ == "__main__":
    main(sys.argv)
