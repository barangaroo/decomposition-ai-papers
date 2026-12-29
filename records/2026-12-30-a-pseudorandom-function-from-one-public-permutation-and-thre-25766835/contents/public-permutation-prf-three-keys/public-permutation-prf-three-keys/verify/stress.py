#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Stress tests for the computational claims.

1. Method A (micro_test.py) against Method B (verify_independent.py): the baseline two-query
   advantages (10 groups), the three-key adaptive advantages (2 groups, three budgets), the 65
   Lemma 5 counts, the 9 ideal acceptance probabilities.
2. Boundary cases: f = 33N/192 and k = N/192 exactly in Lemma 5 (N = 384, k = 2); N = 192, k = 1;
   q_c = M in the three-key construction (M = 2); N = 8 for the cyclic separated domain.
3. Mutations: each mutated statement must be refuted by its own assertion (message starting MUTANT).
4. python3 -O is refused by micro_test.py, verify_independent.py, stress.py and the figure script.
"""

from fractions import Fraction
from pathlib import Path
import subprocess
import sys

import micro_test as A
import verify_independent as B

HERE = Path(__file__).resolve().parent


def must_fail(name, fn):
    try:
        fn()
    except AssertionError as err:
        if not str(err).startswith("MUTANT"):
            raise SystemExit("MUTATION REFUTED BY THE WRONG CHECK: %s (%r)" % (name, err))
        return name
    raise SystemExit("MUTATION SURVIVED: " + name)


def recompute():
    n = 0
    a_base = A.check_baseline()
    b_base = {G.name: B.b1_baseline(G) for G in B.BASE_GROUPS}
    assert a_base == b_base
    n += len(a_base)
    a_tk = A.check_three_key(a_base)
    for (Ga, H), (Gb, _) in zip(((A.Cyclic(4), [0, 2]), (A.Xor(2), [0, 1])), ((B.Zn(4), [0, 2]), (B.F2(2), [0, 1]))):
        b = (B.b2_three_key(Gb, H, 0, 2), B.b2_three_key(Gb, H, 1, 2), B.b2_three_key(Gb, H, 2, 2))
        assert a_tk[Ga.name] == b
        n += 3
    b_l3 = B.b3_lemma3()
    for G in (A.Cyclic(192), A.Dihedral(96), A.Cyclic(384)):
        N = G.N
        fmax = 33 * N // 192
        Fs = [list(range(fmax)), list(range(0, 2 * fmax, 2)), list(range(fmax // 2)), [],
              [(7 * i * i + 3 * i) % N for i in range(fmax)]]
        lam_sets = [[1], [N // 2], [5]]
        if N // 192 >= 2:
            lam_sets += [[1, 1], [1, G.inv(1)], [N // 2, N // 2], [3, 7]]
        for fi, F in enumerate(Fs):
            F = sorted(set(F))
            for lams in lam_sets:
                assert A.rod_count(G, F, lams) == b_l3[(G.name, fi, tuple(lams))]
                n += 1
    assert A.check_consistency_test() == B.b4_consistency()
    n += 9
    return n


def boundary():
    n = 0
    G = A.Cyclic(384)
    F = list(range(66))  # f = 33 N / 192 exactly
    for lams in ([1, 1], [192, 192], [3, 7]):  # k = N/192 = 2 exactly
        assert A.rod_count(G, F, lams) >= A.lemma3_rhs_upper(384, 66, lams, G)
        n += 1
    G = A.Cyclic(192)
    assert A.rod_count(G, list(range(33)), [1]) >= A.lemma3_rhs_upper(192, 33, [1], G)
    n += 1
    tk = A.ThreeKey(A.Cyclic(4), [0, 2])
    assert tk.M == 2 and tk.adv(0, 2) == tk.adv(1, 2)  # q_c = M
    n += 1
    D = range(8 // 4)
    assert 2 * len({(a - b) % 8 for a in D for b in D}) < 8
    n += 1
    return n


def mutations():
    killed = []
    Z4 = A.ThreeKey(A.Cyclic(4), [0, 2])

    def m1():
        assert Z4.adv(2, 2) == Z4.adv(0, 2), "MUTANT: Adv(2,2) = Adv(0,2)"
    killed.append(must_fail("primitive queries never help", m1))

    def m2():
        assert Z4.adv(1, 1) == Fraction(1, 4), "MUTANT: Adv(1,1) = 1/N"
    killed.append(must_fail("one construction query has advantage 1/N", m2))

    def m3():
        G = A.Cyclic(7)
        N = 7
        s = 0
        for y1 in range(N):
            for y2 in range(N):
                if y1 != y2:
                    r = sum(1 for k in range(N) if k not in (y1, y2)
                            and G.mul(G.mul(G.inv(k), y1), G.mul(G.inv(k), y2)) == 0)
                    s += max(0, 2 * (N - 2) - N * r)
        assert Fraction(s, N * N * (N - 1) * (N - 2) * (N - 3)) == A.baseline_two_query_adv(G), "MUTANT: 2(N-2)"
    killed.append(must_fail("baseline formula with 2(N-2)", m3))

    def m4():
        G = A.Xor(3)
        assert A.baseline_two_query_adv(G) <= Fraction(2, 8 * 5), "MUTANT: bound 2/(N(N-3))"
    killed.append(must_fail("baseline bound 2/(N(N-3))", m4))

    def m5():
        assert A.baseline_two_query_adv(A.Cyclic(7)) == Fraction(3, 7 * 5), "MUTANT: odd N gives 3/(N(N-2))"
    killed.append(must_fail("odd N equality 3/(N(N-2))", m5))

    def m6():
        G = A.Cyclic(192)
        F = list(range(33))
        c = A.rod_count(G, F, [96])
        assert c >= 192 * (1 - Fraction(33, 192)) ** 2, "MUTANT: Lemma 5 without the loss factor"
    killed.append(must_fail("Lemma 5 without the exponential loss", m6))

    def m7():
        G, H = A.Cyclic(8), [0, 2, 4, 6]
        prim, cons = [(0, 3), (5, 1)], [(0, 2), (1, 6)]
        cross = {G.mul(d1, G.inv(d0)) for d0 in H for d1 in H}
        for key in [(a, b, c) for a in range(8) for b in range(8) for c in range(8) if G.mul(G.inv(b), a) not in cross]:
            rf = A.rho_formula(G, H, prim, cons, key)
            if rf is None:
                continue
            h = sum(1 for x, _ in cons if G.mul(key[0], H[x]) in dict(prim) or G.mul(key[1], H[x]) in dict(prim))
            if h == 0:
                continue
            fixed = rf * A.falling(8 - 2, h) / 8 ** h  # drop the factor N^h/(N-f)_h
            assert fixed == A.rho_direct(G, H, prim, cons, key), "MUTANT: identity (3.2) without N^h/(N-f)_h"
    killed.append(must_fail("identity (3.2) without its pinned factor", m7))

    def m8():
        # pinned value z = v*(u) y K2^{-1} instead of v*(u) K2^{-1} y: wrong in a non-abelian group
        G, H = A.Dihedral(4), [0, 1, 2, 3]
        cross = {G.mul(d1, G.inv(d0)) for d0 in H for d1 in H}
        prim, cons = [(2, 2), (7, 0)], [(1, 4), (2, 4)]
        bad = 0
        for key in [(a, b, c) for a in range(8) for b in range(8) for c in range(8) if G.mul(G.inv(b), a) not in cross]:
            k0, k1, k2 = key
            pmap = dict(prim)
            for x, y in cons:
                u, w = G.mul(k0, H[x]), G.mul(k1, H[x])
                if u in pmap and w not in pmap:
                    wrong = G.mul(G.mul(pmap[u], y), G.inv(k2))
                    right = G.mul(G.mul(pmap[u], G.inv(k2)), y)
                    bad += wrong != right
        assert bad == 0, "MUTANT: pinned value with the factors in the wrong order"
    killed.append(must_fail("pinned value, wrong order of factors", m8))

    def m9():
        assert all(a <= Fraction(1, 2) / 64 for _, a in A.check_consistency_test()), "MUTANT: acceptance <= alpha/N^2"
    killed.append(must_fail("ideal acceptance at most alpha/N^2", m9))

    def m10():
        for N in range(8, 200):
            D = range(N // 4 + 1)
            assert 2 * len({(a - b) % N for a in D for b in D}) < N, "MUTANT: cyclic domain of size N/4 + 1"
    killed.append(must_fail("cyclic separated domain one element larger", m10))

    def m11():
        for r in A.primes_upto(200):
            if r >= 5:
                m = r // 4
                assert 5 * m >= r, "MUTANT: m = floor(r/4) cosets"
    killed.append(must_fail("prime index with floor(r/4) cosets", m11))

    def m12():
        # Lemma 5 applied beyond its range: f = N/2 (F and F lam^-1 disjoint) leaves no rod at all
        G = A.Cyclic(192)
        F = list(range(96))
        assert A.rod_count(G, F, [96]) >= A.lemma3_rhs_upper(192, 96, [96], G), "MUTANT: Lemma 5 with f = N/2"
    killed.append(must_fail("Lemma 5 beyond its range (f = N/2)", m12))

    return killed


def optimized_refused():
    scripts = [HERE / "micro_test.py", HERE / "verify_independent.py", HERE / "stress.py",
               HERE.parent / "paper" / "figures" / "make_figure1.py"]
    n = 0
    for s in scripts:
        if not s.exists():
            continue
        r = subprocess.run([sys.executable, "-O", str(s)], capture_output=True, text=True, cwd=str(s.parent))
        assert r.returncode != 0 and "requires assertions" in (r.stderr + r.stdout), s.name
        n += 1
    return n


def main():
    rc = recompute()
    bd = boundary()
    k = mutations()
    ok = optimized_refused()
    print("STRESS_OK: %d exact cross-checks (Method A = Method B), %d boundary cases, %d mutations rejected, "
          "-O refused by %d scripts." % (rc, bd, len(k), ok))


if __name__ == "__main__":
    main()
