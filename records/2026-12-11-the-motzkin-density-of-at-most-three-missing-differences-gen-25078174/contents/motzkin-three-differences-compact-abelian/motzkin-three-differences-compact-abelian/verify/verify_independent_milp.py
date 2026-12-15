"""Verifier 2 (independent, zero shared code): Direct MILP / exact-character cross-check.

Independently computes exact kappa_G(D) directly on the character group (without using
stepped tori, Eulerian orientations, or Lagrange splitting) and cross-checks against:
  1. Maximum independent-set densities of twisted finite quotients of Z x H (Subcases 3a, 3b, 3c,
     including non-surjective D and non-cyclic H), computed by a floating-point MILP solver (SciPy HiGHS).
     The script asserts that none of them exceeds kappa, and checks in exact arithmetic an explicit
     periodic D-avoiding set of density kappa.
  2. Explicit worked example in T: D = {alpha, 2*alpha + 1/5, 5*alpha + 2/5} (alpha irrational),
     where Gamma = Z x Z/5Z (non-primitive Lambda, not covered by the Z-only theorem).
  3. Tamper-rejection negative controls (ensuring the assertions actually fail on corrupted inputs).
"""

from fractions import Fraction
from math import gcd
import itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix


def circ_dist(q: Fraction) -> Fraction:
    f = q - int(q // 1)
    return min(f, 1 - f)


def exact_kappa_Z_H(D, mods):
    """Compute exact kappa_{Z x H}(D) by scanning all characters psi in H_hat and critical times t."""
    # Characters of Z/m1 x ... x Z/mk are indexed by c in prod(range(m_i))
    best = Fraction(0)
    best_char = None
    for c in itertools.product(*(range(m) for m in mods)):
        shifts = [sum(Fraction(ci * ri, mi) for ci, ri, mi in zip(c, r, mods)) for _, r in D]
        ds = [d for d, _ in D]
        cands = {Fraction(0)}
        # Critical points: (d_i + d_j)*t + shift_i + shift_j in Z, or d_i*t + shift_i in Z + 1/2
        for (di, si), (dj, sj) in itertools.combinations(zip(ds, shifts), 2):
            p = di + dj
            if p > 0:
                for k in range(p):
                    cands.add((k - si - sj) / p)
            if di != dj:
                d_diff = di - dj
                s_diff = si - sj
                if d_diff < 0:
                    d_diff, s_diff = -d_diff, -s_diff
                for k in range(d_diff):
                    cands.add((k - s_diff) / d_diff)
        for di, si in zip(ds, shifts):
            if di > 0:
                for k in range(di):
                    cands.add((Fraction(1, 2) + k - si) / di)
        for t in cands:
            val = min(circ_dist(di * t + si) for di, si in zip(ds, shifts))
            if val > best:
                best = val
                best_char = (t, c)
    return best, best_char


def verify_periodic_witness(D, mods, kap, char):
    """Build explicit finite-index periodic avoiding set from rational character (t, c) and check density == kap."""
    t, c = char
    # Order Q of character chi(n, y) = n*t + sum c_j*y_j/m_j mod 1
    Q = t.denominator
    for ci, mi in zip(c, mods):
        g = gcd(ci, mi)
        q_i = mi // g
        Q = Q * q_i // gcd(Q, q_i)
    K_frac = kap * Q
    assert K_frac.denominator == 1
    K = int(K_frac)

    # Check avoidance on a full fundamental domain [0, Q) x H
    H_elems = list(itertools.product(*(range(m) for m in mods)))
    def chi_num(n, y):
        val = n * t + sum(Fraction(ci * yi, mi) for ci, yi, mi in zip(c, y, mods))
        num = val * Q
        assert num.denominator == 1
        return int(num) % Q

    A = {(n, y) for n in range(Q) for y in H_elems if chi_num(n, y) < K}
    assert Fraction(len(A), Q * len(H_elems)) == kap
    for (n, y) in A:
        for (di, ri) in D:
            n2 = (n + di) % Q
            y2 = tuple((yi + rii) % mi for yi, rii, mi in zip(y, ri, mods))
            assert (n2, y2) not in A, "Witness is not D-avoiding!"
    return Q


def milp_max_twisted_quotient(D, mods, max_P=10):
    """Independent MILP over twisted quotients (Z x H) / <(P, s)>."""
    H_elems = list(itertools.product(*(range(m) for m in mods)))
    m = len(H_elems)
    h_to_idx = {h: idx for idx, h in enumerate(H_elems)}
    best = Fraction(0)
    solved = 0
    for P in range(1, max_P + 1):
        N = P * m
        if N > 50:
            continue
        for s in H_elems:
            edges = set()
            loop = False
            for x in range(P):
                for hi, h in enumerate(H_elems):
                    u = x * m + hi
                    for di, ri in D:
                        q, rx = divmod(x + di, P)
                        nh = tuple((h[j] + ri[j] + q * s[j]) % mods[j] for j in range(len(mods)))
                        v = rx * m + h_to_idx[nh]
                        if u == v:
                            loop = True
                            break
                        edges.add((u, v) if u < v else (v, u))
                    if loop:
                        break
                if loop:
                    break
            if loop:
                continue
            edges = list(edges)
            A = lil_matrix((len(edges), N))
            for idx, (u, v) in enumerate(edges):
                A[idx, u] = 1
                A[idx, v] = 1
            res = milp(
                c=-np.ones(N),
                constraints=LinearConstraint(A.tocsc(), -np.inf, np.ones(len(edges))),
                integrality=np.ones(N),
                bounds=Bounds(0, 1),
            )
            assert res.success, f"MILP solver failed: {res.message}"
            obj = -res.fun
            assert abs(obj - round(obj)) < 1e-6, f"Non-integer MILP objective: {obj}"
            val = Fraction(int(round(obj)), N)
            solved += 1
            if val > best:
                best = val
    assert solved >= 1, "no finite quotient was solved for this case"
    return best


def main():
    cases = [
        # Worked example in T: {alpha, 2*alpha + 1/5, 5*alpha + 2/5} -> Z x Z/5Z
        ("T worked example (Z x Z/5Z)", [(1, (0,)), (2, (1,)), (5, (2,))], (5,)),
        # Non-trivial torsion boost above Z-only lonely runner 1/4: {(1,1), (2,3), (3,4)} in Z x Z/15Z
        ("Torsion boost (Z x Z/15Z)", [(1, (1,)), (2, (3,)), (3, (4,))], (15,)),
        # Non-cyclic H = Z/2 x Z/2, Subcase 3a
        ("Non-cyclic Z x (Z/2)^2 (3a)", [(1, (1, 0)), (2, (0, 1)), (3, (1, 1))], (2, 2)),
        # Non-cyclic H = Z/2 x Z/4, Subcase 3a
        ("Non-cyclic Z x Z/2 x Z/4 (3a)", [(1, (1, 0)), (2, (0, 1)), (5, (1, 2))], (2, 4)),
        # Subcase 3b (one torsion element, order 2)
        ("Subcase 3b order-2 torsion", [(2, (0,)), (3, (1,)), (0, (1,))], (2,)),
        # Subcase 3b non-cyclic
        ("Subcase 3b Z x Z/2 x Z/3", [(1, (1, 0)), (2, (0, 1)), (0, (1, 2))], (2, 3)),
        # Subcase 3c non-surjective H' < H (H = Z/10Z, H' = 2Z/10Z = Z/5Z, K5 obstruction!)
        ("Subcase 3c proper subgroup H'=Z/5 < Z/10", [(1, (1,)), (0, (2,)), (0, (4,))], (10,)),
        # Subcase 3c non-cyclic H = Z/3 x Z/3
        ("Subcase 3c Z x (Z/3)^2", [(1, (1, 1)), (0, (1, 0)), (0, (1, 2))], (3, 3)),
        # Non-surjective Z-component (gcd(d)=2)
        ("Non-primitive gcd(d)=2", [(2, (0,)), (4, (1,)), (6, (2,))], (3,)),
    ]

    for label, D, mods in cases:
        kap, ch = exact_kappa_Z_H(D, mods)
        Q = verify_periodic_witness(D, mods, kap, ch)
        m = 1
        for mm in mods:
            m *= mm
        milp_val = milp_max_twisted_quotient(D, mods, max_P=max(2, 45 // m))
        assert milp_val <= kap, f"VIOLATION on {label}: MILP {milp_val} > kappa {kap}!"
        print(f"  [OK] {label}: kappa={kap} (period Q={Q}, char={ch}), MILP<=kappa ({milp_val})")

    # Negative tamper control: verify that Z/8Z with D={1,3,4} REALLY fails kappa == Md
    kap_fin = max(min(circ_dist(Fraction(c * d, 8)) for d in (1, 3, 4)) for c in range(8))
    assert kap_fin == Fraction(1, 8)
    # Check A = {0, 2} avoids {1, 3, 4} mod 8 and beats kappa_fin
    A_ce = {0, 2}
    assert all((x - y) % 8 not in {1, 3, 4, 5, 7} for x in A_ce for y in A_ce)
    assert Fraction(len(A_ce), 8) > kap_fin

    # Tamper control on verify_periodic_witness: inflating K by 1 (from 7 to 8, i.e. +1/15) must fail D-avoidance!
    D_t, mods_t = [(1, (0,)), (2, (1,)), (5, (2,))], (5,)
    kap_t, ch_t = exact_kappa_Z_H(D_t, mods_t)
    caught = False
    try:
        verify_periodic_witness(D_t, mods_t, kap_t + Fraction(1, 15), ch_t)
    except AssertionError as exc:
        assert "not D-avoiding" in str(exc), f"Unexpected assertion failure: {exc}"
        caught = True
    assert caught, "Tamper control failed to catch inflated density!"

    print("VERIFIER 2 PASS: All 9 cross-family cases, sharpness witness, and tamper rejection verified.")


if __name__ == "__main__":
    main()
