#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Stress file for the statements added in version 2 (Corollary 2.4, Proposition 2.5, Theorem 5).

  * cross-checks: counts of Theorem 5 instances by Method A (bitset recursion on a Cayley table) and
    Method B (set arithmetic on its own group elements); series coefficients by repeated squaring (A) and
    by the power recurrence (B);
  * boundary cases;
  * mutated statements, each of which must be refuted by its own assertion (message starting "MUTANT");
  * refusal of python -O by every program.
"""

from fractions import Fraction
import math
import subprocess
import sys

import micro_test as mt
import micro_test_v2 as A
import verify_independent_v2 as B


def cross_counts() -> int:
    pairs = [
        (mt.make_cyclic_group(128), B.cyclic(128), lambda i: i),
        (mt.make_elem_abelian_2(7), B.xor_group(7), lambda i: i),
        (mt.make_dihedral_group(64), B.dihedral(64), lambda i: (i % 64, i // 64)),
    ]
    st = 31337
    n = 0
    for GA, GB, f in pairs:
        N = GA.N
        for Fsize in (0, N // 8, N // 4):
            Fa = set(range(5, 5 + Fsize))
            Fb = {f(x) for x in Fa}
            for sh in ([(0, 1), (0,), (0,)], [(0, 3), (0, 1)], [(0, 1), (0, 2), (0,)]):
                for nn in (0, 5, N // 8):
                    noneq = []
                    for _ in range(nn):
                        st = A.lcg(st)
                        j = 1 + st % (len(sh) - 1)
                        st = A.lcg(st)
                        l = st % j
                        st = A.lcg(st)
                        noneq.append((j, st % len(sh[j]), l, (st >> 3) % len(sh[l]), (st >> 5) % N))
                    free = [x for x in range(N) if x not in Fa]
                    E = set(free[7:7 + N // 16])
                    # Method A
                    va = []
                    for c in sh:
                        m = 0
                        for g in range(N):
                            if all(GA.mul[g][a] not in Fa for a in c):
                                m |= 1 << g
                        va.append(m)
                    badE = {GA.mul[x][GA.inv[sh[-1][0]]] for x in E}
                    for g in badE:
                        va[-1] &= ~(1 << g)
                    ca = A.count_constrained(GA, va, A.system_constraints(GA, sh, noneq))
                    # Method B
                    shb = [tuple(f(a) for a in c) for c in sh]
                    nb = [(j, a, l, b, f(lam)) for (j, a, l, b, lam) in noneq]
                    roots = [{g for g in GB.elems if all(GB.op(g, a) not in Fb for a in c)} for c in shb]
                    bad = [set() for _ in shb]
                    bad[-1] = {GB.op(f(x), GB.inv[shb[-1][0]]) for x in E}
                    cb = B.count_roots(GB, shb, roots, nb, bad)
                    assert ca == cb, (GA.name, sh, nn, ca, cb)
                    n += 1
    return n


def cross_series() -> int:
    n = 0
    for N, Q in [(16, 2), (64, 8), (81, 3), (4 ** 6, 8), (4 ** 8, 16), (9 ** 4, 9), (9 ** 6, 27), (25 ** 4, 25)]:
        K = 40
        assert A.line_series(N, Q, K) == B.series_recurrence(N, Q, K)
        n += 1
    return n


def boundaries() -> int:
    n = 0
    for N, Q in [(16, 2), (4 ** 6, 8), (25 ** 4, 25)]:
        assert A.z_closed(N, Q, 1) == 1
        n += 1
    # V = G (h = 1): k lines are pairwise disjoint iff parallel and distinct
    assert A.z_closed(16, 4, 2) == Fraction(5 * 4 * 3, (5 * 4) ** 2)
    n += 1
    # d_j = 1/2 exactly is accepted; one more exclusion is rejected by the hypothesis check
    G = mt.make_cyclic_group(128)
    sh = [(0, 1), (0,), (0,)]
    free = list(range(128))
    E = set(free[10:10 + 64])
    assert A.theorem5_instance(G, sh, set(), [], [(2, 0, E)]) is not None
    assert A.theorem5_instance(G, sh, set(), [], [(2, 0, E | {5})]) is None
    n += 2
    # singletons need sigma_{j-1} <= N'/4: on Z/16, five singletons (sigma = 4 before the last) are accepted,
    # six (sigma = 5) are rejected
    G16 = mt.make_cyclic_group(16)
    r5 = A.theorem5_instance(G16, [(0,)] * 5, set(), [], [])
    assert r5 is not None and r5["count"] == mt.ff_int(16, 5)
    assert A.theorem5_instance(G16, [(0,)] * 6, set(), [], []) is None
    n += 2
    # Corollary 2.4 at its smallest admissible xi = 64 ell, ell = 2: Q = 64
    N = (128) ** 4
    assert A.cor24_point(2, N, 14, 128, 81)
    n += 1
    return n


def mutations() -> int:
    killed = 0

    def expect_fail(fn, name):
        nonlocal killed
        try:
            fn()
        except AssertionError as ex:
            assert str(ex).startswith("MUTANT"), (name, str(ex))
            killed += 1
            return
        raise SystemExit(f"mutation not refuted: {name}")

    name, G, Q, lines = A.spreads_for_check()[0]  # (Z/4)^2, Q = 2, h = 4
    N = G.N
    tot2 = sum(A.count_constrained(G, [(1 << N) - 1] * 2, A.system_constraints(G, [lines[a], lines[b]], []))
               for a in range(Q + 1) for b in range(Q + 1))
    truth = Fraction(tot2, (Q + 1) ** 2 * N ** 2)
    h = N // (Q * Q)

    def m1():  # drop the "- Q" correction for empty cosets: constant term Q + 1 instead of 1
        poly = [Q + 1] + [(Q + 1) * math.comb(Q, m) for m in range(1, Q + 1)]
        acc = [1, 0, 0]
        for _ in range(h):
            acc = A._mul_trunc(acc, poly[:3], 2)
        wrong = Fraction(2 * acc[2], (h * (Q + 1) * Q) ** 2)
        assert wrong == truth, "MUTANT 1: closed form without the correction for empty cosets refuted by enumeration"

    def m2():  # lines in one coset counted as disjoint whenever their shifts differ, whatever the directions
        poly = [1] + [(Q + 1) ** m * math.perm(Q, m) // math.factorial(m) for m in range(1, 3)]
        acc = [1, 0, 0]
        for _ in range(h):
            acc = A._mul_trunc(acc, poly, 2)
        wrong = Fraction(2 * acc[2], (h * (Q + 1) * Q) ** 2)
        assert wrong == truth, "MUTANT 2: same-coset disjointness without the common direction refuted by enumeration"

    def m3():  # a violation one step below the least violating k
        lab, Nv, Qv, km = A.VIOLATIONS[0]
        flags = A.violation_data(Nv, Qv, km)
        assert flags[km - 1], "MUTANT 3: violation at k_min - 1 for (Z/4Z)^6 refuted by exact integers"

    def m4():  # Theorem 5 without the non-equation term
        G128 = mt.make_cyclic_group(128)
        sh = [(0, 1), (0,), (0,)]
        st = 4242
        noneq = []
        for _ in range(32):
            st = A.lcg(st)
            noneq.append((2, 0, st % 2, 0, (st >> 4) % 128))
        r = A.theorem5_instance(G128, sh, set(), noneq, [])
        assert r is not None
        lo, _ = mt.exp_interval_frac(r["exp_secant"] + r["penalty"])
        assert r["ratio"] >= lo, "MUTANT 4: Theorem 5 without the term for non-equations refuted by an exact count"

    def m5():  # special case without the factor for non-equations
        G128 = mt.make_cyclic_group(128)
        sh = [(0, 1), (0, 5)]
        st = 4242
        noneq = []
        for _ in range(64):
            st = A.lcg(st)
            noneq.append((1, st % 2, 0, (st >> 3) % 2, (st >> 5) % 128))
        c = A.count_constrained(G128, [(1 << 128) - 1] * 2, A.system_constraints(G128, sh, noneq))
        assert Fraction(c * 128 ** 2, mt.ff_int(128, 4)) >= 1, "MUTANT 5: special case without the non-equation factor refuted"

    def m6():  # special case with constant 1/2 in place of 2.4
        G128 = mt.make_cyclic_group(128)
        sh = [(0, 1), (0, 5)]
        st = 4242
        noneq = []
        for _ in range(64):
            st = A.lcg(st)
            noneq.append((1, st % 2, 0, (st >> 3) % 2, (st >> 5) % 128))
        c = A.count_constrained(G128, [(1 << 128) - 1] * 2, A.system_constraints(G128, sh, noneq))
        lo, _ = mt.exp_interval_frac(Fraction(-64, 2 * 128))
        assert Fraction(c * 128 ** 2, mt.ff_int(128, 4)) >= lo, "MUTANT 6: special case with constant 1/2 refuted"

    def m7():  # the bound p_0 <= c max(N/xi^2, sqrt N) of the proof of Corollary 2.4 with c = 20 ell + 1 in place of 20 ell^2 + 1
        for ell in (3, 5, 7):
            n0 = 1
            while ell ** n0 < (64 * ell) ** 4:
                n0 += 1
            for n in range(n0, n0 + 4):
                Nn = ell ** n
                for a in range(1, n):
                    xi = ell ** a - 1
                    if 64 * ell <= xi <= Nn:
                        assert A.cor24_point(ell, Nn, n, xi, 20 * ell + 1), "MUTANT 7: the proof's bound on p_0 with 20 ell + 1 refuted"

    def m8():  # Theorem 5 without the term 2.2 * sum_{j>k} d_j for the components of size one
        G128 = mt.make_cyclic_group(128)
        r = A.theorem5_instance(G128, [(0, 1), (0,), (0,)], set(), [], [(2, 0, set(range(10, 74)))])
        assert r is not None and r["d"][2] == Fraction(1, 2)
        lo, _ = mt.exp_interval_frac(r["exp_secant"] + Fraction(22, 10) * r["d"][2])
        assert r["ratio"] >= lo, "MUTANT 8: Theorem 5 without the term for components of size one refuted by an exact count"

    for f, nm in ((m1, "m1"), (m2, "m2"), (m3, "m3"), (m4, "m4"), (m5, "m5"), (m6, "m6"), (m7, "m7"), (m8, "m8")):
        expect_fail(f, nm)
    return killed


def refuse_O() -> int:
    n = 0
    for f in ("micro_test.py", "verify_independent.py", "stress.py", "micro_test_v2.py", "verify_independent_v2.py", "stress_v2.py"):
        r = subprocess.run([sys.executable, "-O", f], capture_output=True, text=True)
        assert r.returncode != 0 and "requires assertions" in r.stderr, f
        n += 1
    return n


def main() -> None:
    cc = cross_counts()
    cs = cross_series()
    bd = boundaries()
    mu = mutations()
    ro = refuse_O()
    print(f"STRESS_V2_OK: {cc} counts equal between Method A and Method B, {cs} series equal, {bd} boundary cases, "
          f"{mu} mutations rejected, -O refused by {ro} scripts.")


if __name__ == "__main__":
    main()
