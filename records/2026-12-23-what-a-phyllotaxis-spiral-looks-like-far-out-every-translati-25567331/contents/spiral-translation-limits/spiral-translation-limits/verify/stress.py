"""Stress tests: try to break the statements by independent recomputation, boundary cases and mutations.

[1] necessity of the accessible region recomputed from exact lattice reduction of Lambda(t)
    for random turns with bounded digits, without the product formula;
[2] the splice construction of the product test (sufficiency): target shape versus the reduced shape of Lambda(t);
[3] the linear model for growth rates s != 1/2: brute-force shortest length versus the convergent formula, and the
    closed-form minimum of one term (floating point, a sanity check of the calculus, not a proof);
[4] boundary cases: the shifted-product lemma fails at D = 3; the 41/8 lattice is excluded by depth-2 cylinders; the
    threshold lattice for D = 4 sits exactly on the boundary; random accessible targets for D = 4 survive
    a depth-limited cylinder search with outward-rounded hulls;
[5] mutations of the checks in formulas.py and of the splice, each of which must be rejected;
[6] python -O is refused by formulas.py and stress.py.
Every summary line is printed only after its assertions pass. Usage: python3 stress.py
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as Fr
from math import sqrt, pi, floor
import random
import subprocess
import sys
from pathlib import Path

import formulas as F

HERE = Path(__file__).resolve().parent
N_ALPHAS = 30        # random turns per ceiling in [1]
N_TIMES = 12         # times t per turn in [1]
N_SPLICE = 60        # random targets in [2]
SPLICE_TOL = 1e-9
KMAX = 200000        # brute-force range in [3]


# ---------------------------------------------------------------- helpers
def cf_value(digits):
    x = Fr(0)
    for d in reversed(digits):
        x = 1 / (d + x)
    return x


def convergents(digits):
    """q_j for alpha = [0; digits]."""
    q0, q1 = 0, 1
    out = [1]
    for d in digits:
        q0, q1 = q1, d * q1 + q0
        out.append(q1)
    return out


def reduce_shape(alpha, t):
    """Exact Lagrange-Gauss reduction of Lambda(t) = {(k/t, t(k alpha - m))}; returns (R^2, |h|)."""
    u = [Fr(1) / t, t * alpha]
    v = [Fr(0), t]
    dot = lambda x, y: x[0] * y[0] + x[1] * y[1]
    while True:
        if dot(u, u) > dot(v, v):
            u, v = v, u
        mu = dot(u, v) / dot(u, u)
        r = floor(mu + Fr(1, 2))
        v = [v[0] - r * u[0], v[1] - r * u[1]]
        if dot(v, v) >= dot(u, u):
            break
    s2 = dot(u, u)
    h = dot(u, v) / s2
    assert abs(h) <= Fr(1, 2)
    det = u[0] * v[1] - u[1] * v[0]
    assert abs(det) == 1
    return 1 / (s2 * s2), abs(h)


def nint(x):
    return abs(x - floor(x + Fr(1, 2)))


# ---------------------------------------------------------------- [1]
def stress_necessity(seed=11):
    rng = random.Random(seed)
    worst = {}
    count = 0
    for D in (3, 4, 5):
        bound_gap = []
        for _ in range(N_ALPHAS):
            digits = [rng.randint(1, D) for _ in range(90)]
            alpha = cf_value(digits)
            q = convergents(digits)
            for _ in range(N_TIMES):
                n = rng.randint(15, 40)
                t = Fr(q[n]) / Fr(rng.randint(300, 3000), 1000)
                R2, h = reduce_shape(alpha, t)
                rhs = Fr(D * D + 4 * D, 4) - nint(Fr(D, 2) - h) ** 2
                assert R2 <= rhs + Fr(1, 10**6), (D, digits[:10], n, float(R2), float(rhs))
                bound_gap.append(float(rhs - R2))
                count += 1
        worst[D] = min(bound_gap)
    return count, worst


# ---------------------------------------------------------------- [2]
def splice_shape(D, k, j, h, a_digits, b_digits, rng, mutate=False):
    a = cf_value(a_digits)
    b = cf_value(b_digits)
    R2 = (j + h + a) * (k - j - h + b)
    hp = -j - h
    S = k + a + b
    R = sqrt(float(R2))
    X = sqrt((1 / R) * float((k + b + hp) / S))
    prefix = [rng.randint(1, D) for _ in range(10)]
    pad = [1] if rng.random() < 0.5 else []
    kk = k + 1 if mutate else k
    digits = prefix + pad + list(reversed(a_digits)) + [kk] + b_digits + [rng.randint(1, D) for _ in range(40)]
    n = len(prefix) + len(pad) + len(a_digits)
    alpha = cf_value(digits)
    q = convergents(digits)
    t = Fr(q[n]) / Fr(X)
    R2t, ht = reduce_shape(alpha, t)
    return float(R2), abs(float(h)), float(R2t), float(ht)


def stress_splice(seed=12, mutate=False):
    rng = random.Random(seed)
    D = 4
    done = 0
    maxerr = 0.0
    while done < N_SPLICE:
        k = rng.randint(1, D)
        h = Fr(rng.randint(-500, 500), 1000)
        j = rng.randint(-1, k)
        a_digits = [rng.randint(1, D) for _ in range(25)]
        b_digits = [rng.randint(1, D) for _ in range(25)]
        a, b = cf_value(a_digits), cf_value(b_digits)
        f1, f2 = j + h + a, k - j - h + b
        if f1 <= 0 or f2 <= 0:
            continue
        R2 = f1 * f2
        if R2 < 1 - h * h + Fr(1, 100):      # keep v a strict shortest vector
            continue
        R2a, ha, R2t, ht = splice_shape(D, k, j, h, a_digits, b_digits, rng, mutate)
        err = max(abs(R2a - R2t), abs(ha - ht))
        if not mutate:
            assert err < SPLICE_TOL, (k, j, h, R2a, R2t, ha, ht)
        maxerr = max(maxerr, err)
        done += 1
    return done, maxerr


# ---------------------------------------------------------------- [3]
def lam_brute(alpha, s, t):
    best = 2 * pi * t ** s
    c1, c2 = s * t ** (s - 1), 2 * pi * t ** s
    for k in range(1, KMAX + 1):
        u = (k * alpha) % 1.0
        u = min(u, 1 - u)
        best = min(best, sqrt((c1 * k) ** 2 + (c2 * u) ** 2))
    return best


def lam_conv(alpha, digits, s, t):
    c1, c2 = s * t ** (s - 1), 2 * pi * t ** s
    best = c2
    p0, q0, p1, q1 = 1, 0, 0, 1
    for d in digits:
        p0, q0, p1, q1 = p1, q1, d * p1 + p0, d * q1 + q0
        if q1 > KMAX:
            break
        e = abs(q1 * alpha - p1)
        best = min(best, sqrt((c1 * q1) ** 2 + (c2 * e) ** 2))
    return best


def stress_linear(seed=13):
    rng = random.Random(seed)
    checks = 0
    for digits in ([1] * 60, [rng.randint(1, 4) for _ in range(60)], [2, 7, 1, 30] + [1] * 56):
        alpha = float(cf_value(digits))
        for s in (1 / 3, 2 / 3):
            for t in (50.0, 3000.0, 90000.0):
                delta = 2 * pi * s * t ** (2 * s - 1)
                kbound = sqrt(2 * delta / sqrt(3)) / (s * t ** (s - 1))
                if kbound > KMAX:
                    continue
                a, b = lam_brute(alpha, s, t), lam_conv(alpha, digits, s, t)
                assert abs(a - b) <= 1e-9 * a, (s, t, a, b)
                checks += 1
    brute = checks
    assert brute >= 15, brute
    # closed-form minimum of one term (A k t^-a)^2 + (B u t^(1-a))^2 over t > 0
    for _ in range(200):
        a = rng.uniform(0.05, 0.49)
        A, B = rng.uniform(0.1, 7), rng.uniform(0.1, 7)
        k, u = rng.randint(1, 1000), rng.uniform(1e-4, 0.5)
        f = lambda t: sqrt((A * k * t ** (-a)) ** 2 + (B * u * t ** (1 - a)) ** 2)
        tk = (A * k / (B * u)) * sqrt(a / (1 - a))
        val = (A * k) ** (1 - a) * (B * u) ** a / (a ** (a / 2) * (1 - a) ** ((1 - a) / 2))
        assert abs(f(tk) - val) <= 1e-9 * val
        for eps in (1e-3, -1e-3):
            assert f(tk * (1 + eps)) >= f(tk) * (1 - 1e-12)
        checks += 1
    return brute, checks - brute


# ---------------------------------------------------------------- [4]
def hull_outer(word, lo_l, hi_l, lo_M, hi_M):
    """Outer rational hull of the cylinder phi_word(K) from brackets of l and M."""
    vals = []
    for x in (lo_l, hi_l, lo_M, hi_M):
        y = x
        for d in reversed(word):
            y = 1 / (d + y)
        vals.append(y)
    return min(vals), max(vals)


def product_search(D, A, B, z, depth):
    """Pairs of words (length = depth) whose outward-rounded product hull (A+I)(B+J) contains z."""
    M, l = F.ML(D)
    lo, hi = F.bracket(D * D + 4 * D)
    lo_M, hi_M = (lo - D) / 2, (hi - D) / 2
    lo_l, hi_l = lo_M / D, hi_M / D
    pairs = [((), ())]
    for _ in range(depth + 1):
        keep = []
        for wa, wb in pairs:
            ia = hull_outer(wa, lo_l, hi_l, lo_M, hi_M)
            ib = hull_outer(wb, lo_l, hi_l, lo_M, hi_M)
            if (A + ia[0]) * (B + ib[0]) <= z <= (A + ia[1]) * (B + ib[1]):
                keep.append((wa, wb))
        pairs = keep
        if not pairs or _ == depth:
            break
        pairs = [(wa + (x,), wb + (y,)) for wa, wb in pairs for x in range(1, D + 1) for y in range(1, D + 1)]
        if len(pairs) > 400000:
            pairs = pairs[:400000]
    return len(pairs)


def stress_boundaries(seed=14):
    rng = random.Random(seed)
    # the gap inequality of the shifted-product lemma fails at D = 3
    try:
        F.check_interval_lemma(3)
    except AssertionError:
        pass
    else:
        raise AssertionError("interval lemma unexpectedly holds at D=3")
    # 41/8 at h = 1/2, k = 3, j = 1 (A = B = 3/2) has no cylinder pair at depth 2
    assert product_search(3, Fr(3, 2), Fr(3, 2), Fr(41, 8), 2) == 0
    # threshold lattice for D = 4: h = 1/2, R^2 = 31/4 is on the boundary; layer k = 4, j = 2
    assert Fr(31, 4) == Fr(16 + 16, 4) - nint(Fr(2) - Fr(1, 2)) ** 2
    assert product_search(4, Fr(5, 2), Fr(3, 2), Fr(31, 4), 3) > 0
    assert product_search(4, Fr(5, 2), Fr(3, 2), Fr(31, 4) + Fr(1, 1000), 0) == 0
    # random accessible targets for D = 4 survive the cylinder search (layers in the proof of the accessible region)
    M, l = F.ML(4)
    lo, hi = F.bracket(32)
    Mf, lf = float((lo - 4) / 2), float((lo - 4) / 8)
    survived = 0
    while survived < 25:
        h = Fr(rng.randint(0, 500), 1000)
        top = Fr(8) - nint(Fr(2) - h) ** 2
        R2 = Fr(rng.randint(int(1000 * float(1 - h * h)) + 1, int(1000 * float(top))), 1000)
        ok = False
        for k in range(1, 5):
            x = h - Fr(k, 2)
            x = x - floor(x + Fr(1, 2))          # x = j + h - k/2 with |x| <= 1/2
            A, B = Fr(k, 2) + x, Fr(k, 2) - x
            if (float(A) + lf) * (float(B) + lf) <= float(R2) <= (float(A) + Mf) * (float(B) + Mf):
                assert product_search(4, A, B, R2, 3) > 0, (h, R2, k)
                ok = True
                break
        assert ok, (h, R2)
        survived += 1
    return survived


# ---------------------------------------------------------------- [5]
def must_fail(fn, label):
    try:
        fn()
    except AssertionError:
        return label
    raise AssertionError("mutation not rejected: " + label)


def stress_mutations():
    rejected = [
        must_fail(lambda: F.check_threshold(60, coef=5), "M1 threshold 4/(D^2+4D-1) replaced by 5/(D^2+4D-1)"),
        must_fail(lambda: F.check_small(c41=Fr(51, 10)), "M2 example height 41/8 replaced by 51/10"),
        must_fail(lambda: F.check_small(num235=234), "M3 sign constant 235 sqrt3 replaced by 234 sqrt3"),
        must_fail(lambda: F.check_gram(50, flip=True), "M4 sign of h' flipped in the product test"),
        must_fail(lambda: F.check_cf_bound(D_list=(4,), qmax=2000, const=1), "M5 continued-fraction constant 1/(4(D+1)) replaced by 1/(D+1)"),
        must_fail(lambda: F.check_interval_lemma(4, ratio_bound=Fr(94, 100)), "M6 gap ratio bound 0.95 replaced by 0.94 at D=4"),
    ]
    n, err = stress_splice(seed=15, mutate=True)
    assert err > 1e-3, err
    rejected.append("M7 splice digit k replaced by k+1 (shape error %.3g)" % err)
    def m8():
        # the D=2 obstruction interval must be nonempty; with g(M) and c swapped it is not
        l = F.Q(Fr(-1, 2), Fr(1, 2), 3); M = F.Q(-1, 1, 3)
        g = lambda x: (1 + x) / (3 + 2 * x)
        c = 1 / (2 + 1 / (2 + l))
        lo = (Fr(1, 2) + c) * (Fr(1, 2) + c)          # mutated left end
        hi = (Fr(1, 2) + l) * (Fr(1, 2) + g(M))       # mutated right end
        assert lo < hi
    rejected.append(must_fail(m8, "M8 small-ceiling gap (D=2) with endpoints exchanged"))
    return rejected


def stress_refusals():
    for f in ("formulas.py", "stress.py"):
        r = subprocess.run([sys.executable, "-O", str(HERE / f)], capture_output=True, text=True)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, f


def main():
    count, worst = stress_necessity()
    print(f"[1] necessity of (2) recomputed by exact lattice reduction at {count} times "
          f"({N_ALPHAS} random turns x {N_TIMES} times for D = 3, 4, 5); smallest slack "
          + ", ".join(f"D={D}: {worst[D]:.4f}" for D in sorted(worst)))
    n, err = stress_splice()
    print(f"[2] splice of the product test: {n} random targets with D=4 reproduced, largest shape error {err:.1e} (< {SPLICE_TOL:g})")
    cb, cm = stress_linear()
    print(f"[3] linear model for s != 1/2 (floating point): brute force over |k| <= {KMAX} equals the convergent formula in {cb} cases; closed-form minimum confirmed in {cm} cases")
    s = stress_boundaries()
    print(f"[4] boundaries: shifted-product lemma fails at D=3; 41/8 excluded at depth 2; D=4 threshold lattice on the boundary; {s} random D=4 targets survive a depth-3 cylinder search")
    rej = stress_mutations()
    print(f"[5] mutations: {len(rej)}/{len(rej)} rejected: " + "; ".join(rej))
    stress_refusals()
    print("[6] python -O refused by formulas.py and stress.py")
    print("ALL STRESS CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
