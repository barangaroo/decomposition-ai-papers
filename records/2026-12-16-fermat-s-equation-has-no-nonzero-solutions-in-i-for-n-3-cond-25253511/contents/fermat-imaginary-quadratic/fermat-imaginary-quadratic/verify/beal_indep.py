#!/usr/bin/env python3
"""Independent recount (no code shared with nf_power_search.cpp) of primitive sums X + Y = Z where
X, Y, Z are unit multiples of k-th powers of NON-units (k >= kmin), all of norm < 2^H, in
Z[i] (qi), Z[sqrt(-2)] (q2) and Z[(1+sqrt(-7))/2] (q7).

Every equation u x^p + v y^q = w z^r with x, y, z non-units, p, q, r >= kmin is such a sum (move signs
into the units). Sums with a unit term are the Catalan case (catalan_indep.py). Every hit found is
tested for primitivity with a Euclidean gcd; the run asserts that no primitive hit exists.
Usage: python3 beal_indep.py ring H [kmin=6].  Refuses python -O."""
import sys, math
if not __debug__:
    raise SystemExit("REFUSED: beal_indep.py must not run under python -O")
RINGS = {"qi": (0, -1, [(1, 0), (0, 1), (-1, 0), (0, -1)]),
         "q2": (0, -2, [(1, 0), (-1, 0)]),
         "q7": (1, -2, [(1, 0), (-1, 0)])}

def make(ring):
    s, t, units = RINGS[ring]               # w^2 = s w + t
    def mul(x, y): return (x[0]*y[0] + t*x[1]*y[1], x[0]*y[1] + x[1]*y[0] + s*x[1]*y[1])
    def norm(x): return x[0]*x[0] + s*x[0]*x[1] - t*x[1]*x[1]
    def conj(x): return (x[0] + s*x[1], -x[1])          # conj(w) = s - w
    def divmod_(x, y):
        n = norm(y); q = mul(x, conj(y))                 # x/y = q/n
        best = None
        for a in (math.floor(q[0] / n), math.floor(q[0] / n) + 1):
            for b in (math.floor(q[1] / n), math.floor(q[1] / n) + 1):
                r = (x[0] - mul((a, b), y)[0], x[1] - mul((a, b), y)[1])
                if best is None or norm(r) < norm(best[1]): best = ((a, b), r)
        assert norm(best[1]) < n, "Euclidean step failed"
        return best
    def gcd(x, y):
        while y != (0, 0):
            x, y = y, divmod_(x, y)[1]
        return x
    return mul, norm, units, gcd

def run(ring, H, kmin=6):
    mul, norm, units, gcd = make(ring)
    LIM = 1 << H
    nmax = int(2 ** (H / kmin)) + 2
    B = math.isqrt(4 * nmax) + 2
    P = {}
    for a in range(-B, B + 1):
        for b in range(-B, B + 1):
            x = (a, b); n = norm(x)
            if n <= 1 or n ** kmin >= LIM: continue
            p, y = 1, x
            while True:
                p += 1; y = mul(y, x)
                if n ** p >= LIM: break
                if p >= kmin:
                    for u in units: P[mul(u, y)] = x
    keys = list(P); hits = prim = 0
    for X in keys:
        for Y in keys:
            Z = (X[0] + Y[0], X[1] + Y[1])
            if Z in P:
                hits += 1
                if norm(gcd(X, Y)) == 1:
                    prim += 1
                    if prim <= 3: print("  primitive hit", X, Y, Z)
    print(f"[beal_indep] {ring} H={H} kmin={kmin} twisted_powers={len(P)} hits={hits} primitive={prim}", flush=True)
    return prim, len(P)

if __name__ == "__main__":
    assert run("qi", 12, 2)[0] > 0                    # positive control: primitive sums with squares exist
    ring, H = sys.argv[1], int(sys.argv[2]); kmin = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    assert run(ring, H, kmin)[0] == 0
    print(f"[beal_indep] {ring} H={H}: no primitive sum of three k-th powers (k >= {kmin}) of non-units")
