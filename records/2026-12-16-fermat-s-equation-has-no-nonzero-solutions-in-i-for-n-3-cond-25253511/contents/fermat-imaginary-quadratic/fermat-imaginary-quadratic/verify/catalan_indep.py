#!/usr/bin/env python3
"""Independent recount (no code shared with nf_power_search.cpp) of unit-coefficient Catalan relations
u*x^p + v*y^q = 1 with x, y NON-units, p, q >= kmin and all norms < 2^H, in Z[i] (qi), Z[sqrt(-2)] (q2)
and Z[(1+sqrt(-7))/2] (q7). It lists every unit multiple of every such power and tests X + Y = 1.
Usage: python3 catalan_indep.py ring H [kmin=5]   -> asserts that there is no relation.
control_count(ring, H, kmin) reproduces the number of relations that nf_power_search's catalan mode
lists (see stress.py). Refuses python -O."""
import sys, math
if not __debug__:
    raise SystemExit("REFUSED: catalan_indep.py must not run under python -O")
RINGS = {  # w^2 = s*w + t ; norm(a + b w) = a^2 + s a b - t b^2
    "qi": (0, -1, [(1, 0), (0, 1), (-1, 0), (0, -1)]),
    "q2": (0, -2, [(1, 0), (-1, 0)]),
    "q7": (1, -2, [(1, 0), (-1, 0)]),
}

def powers(ring, H, kmin):
    """Return (set of all unit multiples of x^p, dict class -> one representative, number of bases)."""
    s, t, units = RINGS[ring]
    mul = lambda x, y: (x[0]*y[0] + t*x[1]*y[1], x[0]*y[1] + x[1]*y[0] + s*x[1]*y[1])
    norm = lambda x: x[0]*x[0] + s*x[0]*x[1] - t*x[1]*x[1]
    LIM = 1 << H
    nmax = int(2 ** (H / kmin)) + 2
    B = math.isqrt(4 * nmax) + 2
    S, reps, nbases = set(), {}, 0
    for a in range(-B, B + 1):
        for b in range(-B, B + 1):
            x = (a, b); n = norm(x)
            if n <= 1 or n ** kmin >= LIM: continue
            nbases += 1
            p, y = 1, x
            while True:
                p += 1; y = mul(y, x)
                if n ** p >= LIM: break
                if p >= kmin:
                    cls = [mul(u, y) for u in units]
                    if cls[0] not in S:
                        reps[cls[0]] = y
                    S.update(cls)
    return S, reps, nbases

def run(ring, H, kmin=5):
    S, reps, nb = powers(ring, H, kmin)
    hits = [X for X in S if (1 - X[0], -X[1]) in S]
    print(f"[catalan_indep] {ring} H={H} kmin={kmin} bases={nb} twisted_powers={len(S)} classes={len(reps)} "
          f"catalan_hits={len(hits)}", flush=True)
    return len(S), len(reps), hits

def control_count(ring, H, kmin):
    """#{(class B of powers or B = 1, unit u): B + u != 0 is a unit multiple of a power or a unit}."""
    _, _, units = RINGS[ring]
    S, reps, _ = powers(ring, H, kmin)
    U = set(units); cnt = 0
    for B0 in list(reps.values()) + [(1, 0)]:
        for u in units:
            z = (B0[0] + u[0], B0[1] + u[1])
            if z != (0, 0) and (z in S or z in U): cnt += 1
    return cnt

if __name__ == "__main__":
    ring, H = sys.argv[1], int(sys.argv[2]); kmin = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    _, _, hits = run(ring, H, kmin)
    assert hits == [], hits[:3]
    print(f"[catalan_indep] {ring} H={H}: no relation u x^p + v y^q = 1 with non-units x, y and p, q >= {kmin}")
