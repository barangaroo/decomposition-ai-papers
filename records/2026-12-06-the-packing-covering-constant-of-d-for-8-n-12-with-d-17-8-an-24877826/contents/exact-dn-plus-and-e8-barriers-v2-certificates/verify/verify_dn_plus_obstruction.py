#!/usr/bin/env python3
"""
Verifier 1 (Pure Python 3 Stdlib, Exact Rational Arithmetic):
Certifies exact lambda_1^2, exact nearest-point distance R^2(h_n, D_n^+) to BOTH cosets
of the 2-coset packing D_n^+ = D_n U (D_n + (1/2)^n) for n in {8, 9, 10, 11, 12},
and proves the exact covering-packing ratio lower bound gamma(D_n^+) >= 2*R(h_n)/lambda_1:
  - n=8  (E_8):  gamma >= sqrt(2)    = 1.414214 (tight, E_8 exact)
  - n=9  (D_9^+):  gamma >= sqrt(17/8) = 1.457738 < sqrt(7/3) = 1.527525 (below the lattice value)
  - n=10 (D_10^+): gamma >= sqrt(5/2)  = 1.581139 > sqrt(12/5) = 1.549193 (above the lattice value of zenodo.24527166)
  - n=11 (D_11^+): gamma >= sqrt(21/8) = 1.620185 > sqrt(19/8) = 1.541104 (above the value stated for A_{11}^4)
  - n=12 (D_12^+): gamma >= sqrt(3)    = 1.732051 > sqrt(8/3)  = 1.632993 (above the value of K_{12})
Includes embedded tamper test (perturbing h_11 breaks exact hole bound).
"""
import itertools
import json
import sys
from fractions import Fraction as F


def exact_min_norm2_dn_plus(n):
    """Complete exact box enumeration of all nonzero v in D_n U (D_n + (1/2)^n) with ||v||^2 <= 2."""
    best = None
    kiss = 0
    # Coset 0: z in Z^n, sum(z) even, |z_i| <= 1 (since |z_i|>=2 => ||z||^2 >= 4 > 2)
    for z in itertools.product((-1, 0, 1), repeat=n):
        if sum(z) % 2 != 0:
            continue
        n2 = sum(x * x for x in z)
        if n2 == 0:
            continue
        f = F(n2, 1)
        if best is None or f < best:
            best = f; kiss = 1
        elif f == best:
            kiss += 1
    # Coset 1: z + (1/2)^n, sum(z) even, so coordinate is (2z_i+1)/2 in {..., -3/2, -1/2, 1/2, 3/2, ...}
    # For ||v||^2 <= 2, |2z_i+1| <= 3, and at most one coord can have |2z_i+1|=3 if n<=8, actually check |2z_i+1| in {1,3}
    # Exact safe bound: 4*||v||^2 <= 8 => each (2z_i+1)^2 <= 8 - (n-1) => for n>=8, (2z_i+1)^2 <= 1!
    vals = (-1, 0) if n >= 8 else (-2, -1, 0, 1)
    for z in itertools.product(vals, repeat=n):
        if sum(z) % 2 != 0:
            continue
        n2_4 = sum((2 * x + 1) ** 2 for x in z)
        f = F(n2_4, 4)
        if best is None or f < best:
            best = f; kiss = 1
        elif f == best:
            kiss += 1
    return best, kiss


def exact_dist2_to_dn_plus(h):
    """Exact minimum squared distance from h in Q^n to BOTH cosets of D_n^+,
    proved exact by complete finite box enumeration."""
    n = len(h)
    # Upper bound from trivial candidate 0 in D_n
    ub = sum(x * x for x in h)
    # Better upper bound from nearest integer with even sum
    z0 = [int(round(float(x))) for x in h]
    if sum(z0) % 2 != 0:
        z0[0] += 1
    ub = min(ub, sum((h[i] - z0[i]) ** 2 for i in range(n)))

    # Enumerate ALL z in Z^n such that for each i, (h_i - z_i)^2 <= ub (coset 0)
    def search_coset(shift):
        nonlocal ub
        ranges = []
        for i in range(n):
            c = h[i] - shift
            # Find all integers z with (z - c)^2 <= ub
            # Conservative integer bounds
            lo = int(c.numerator // c.denominator) - 2
            hi = lo + 5
            while F(lo - c) ** 2 <= ub:
                lo -= 1
            while F(hi - c) ** 2 <= ub:
                hi += 1
            valid = [z for z in range(lo, hi + 1) if (F(z) - c) ** 2 <= ub]
            ranges.append(valid)

        best_d = None
        count = 0
        # Branch-and-bound with exact Fraction arithmetic
        def rec(idx, acc, par):
            nonlocal best_d, count
            if best_d is not None and acc > best_d:
                return
            if acc > ub:
                return
            if idx == n - 1:
                for z in ranges[idx]:
                    if (par + z) % 2 != 0:
                        continue
                    d2 = acc + (h[idx] - shift - z) ** 2
                    if best_d is None or d2 < best_d:
                        best_d = d2; count = 1
                    elif d2 == best_d:
                        count += 1
                return
            for z in ranges[idx]:
                rec(idx + 1, acc + (h[idx] - shift - z) ** 2, (par + z) & 1)

        rec(0, F(0), 0)
        return best_d, count

    d0, c0 = search_coset(F(0))
    d1, c1 = search_coset(F(1, 2))
    if d0 < d1:
        return d0, (c0, 0)
    elif d1 < d0:
        return d1, (0, c1)
    else:
        return d0, (c0, c1)


def main():
    # Certified lattice benchmarks (exact gamma^2 = 4*R^2/lambda1^2)
    lat_benchmarks = {
        8:  ("E_8",       F(2, 1)),    # sqrt(2)
        9:  ("lattice of zenodo.24527166",  F(7, 3)),    # sqrt(7/3) = 1.527525
        10: ("lattice of zenodo.24527166", F(12, 5)),   # sqrt(12/5) = 1.549193
        11: ("A_11^4",    F(19, 8)),   # sqrt(19/8) = 1.541104
        12: ("K_12",      F(8, 3)),    # sqrt(8/3)  = 1.632993
    }
    expected_r2 = {
        8:  F(1, 1),
        9:  F(17, 16),
        10: F(5, 4),
        11: F(21, 16),
        12: F(3, 2),
    }

    summary = []
    for n in [8, 9, 10, 11, 12]:
        l1_sq, kiss = exact_min_norm2_dn_plus(n)
        assert l1_sq == F(2, 1), f"Expected lambda1^2=2 for n={n}, got {l1_sq}"
        if n % 2 == 0:
            m = n // 2
            h = [F(1, 2)] * m + [F(0)] * m
        else:
            m = (n - 1) // 2
            h = [F(1, 4)] + [F(1, 2)] * m + [F(0)] * m
        r2, (c0, c1) = exact_dist2_to_dn_plus(h)
        assert r2 == expected_r2[n], f"n={n}: expected R^2={expected_r2[n]}, got {r2}"
        gam2 = 4 * r2 / l1_sq
        bname, b_gam2 = lat_benchmarks[n]
        beats = gam2 < b_gam2
        if n == 9:
            assert beats, "Positive control D_9^+ must beat lattice benchmark!"
        if n in (10, 11, 12):
            assert not beats, f"D_{n}^+ expected to lose to {bname}!"
        row = {
            "n": n, "lambda1_sq": str(l1_sq), "kissing": kiss,
            "hole_R2": str(r2), "nearest_coset_counts": [c0, c1],
            "gamma_lb_sq": str(gam2), "benchmark": bname,
            "benchmark_gamma_sq": str(b_gam2), "obstructed_vs_lattice": (not beats and n >= 10),
        }
        summary.append(row)
        tag = "equals E8 value" if n == 8 else ("below lattice value" if beats else "above lattice value")
        print(f"[checked] n={n:2d}: l1^2={l1_sq}, kiss={kiss:3d}, R^2(h)={str(r2):>5s} (cosets {c0:2d}+{c1:2d}), "
              f"gamma^2 >= {str(gam2):>5s} vs {bname} ({str(b_gam2):>4s}) => {tag}")

    # Tamper test: perturb h_11[0] from 1/4 to 1/2 -> distance drops below 21/16!
    h11_tamper = [F(1, 2)] + [F(1, 2)] * 5 + [F(0)] * 5
    r2_t, _ = exact_dist2_to_dn_plus(h11_tamper)
    assert r2_t < F(21, 16), f"Tamper failed: got {r2_t}"
    print(f"[checked] Tamper test (h_11[0]=1/2): R^2 dropped to {r2_t} < 21/16 (caught)")
    print("ALL ASSERTIONS HELD (Pure Python 3 Stdlib Verifier #1)")


if __name__ == "__main__":
    main()
