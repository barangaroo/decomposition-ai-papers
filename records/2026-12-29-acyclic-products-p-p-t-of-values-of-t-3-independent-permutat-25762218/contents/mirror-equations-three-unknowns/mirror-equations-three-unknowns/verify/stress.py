#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Stress tests: tries to break the computational claims of the paper.

1. Independent recomputation: the exact values of micro_test.py (Method A) for Theorems 2 and 3,
   Propositions 5 and 6 and Corollary 7 are compared with those of verify_independent.py (Method B),
   and so are the Theorem 1(4) and Proposition 4 instances over cyclic groups with N^n <= 200000
   (6 of the 7 and 12 of the 28 cyclic instances) and the 4 singleton counts.
2. Boundary cases: q = 1/17 exactly (Theorem 2), max p_a = N/(2(t-1)) exactly (the second bound of
   Corollary 7, exact total variation), N = 8 in Proposition 6 (no solutions), t = 2 in Proposition 5
   (Note 000108's N(N-2)), a single edge (Theorem 1(1) with one equation; count only).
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
    """The mutated statement must be refuted by its own assertion (message starting with MUTANT)."""
    try:
        fn()
    except AssertionError as err:
        if not str(err).startswith("MUTANT"):
            raise SystemExit("MUTATION REFUTED BY THE WRONG CHECK: %s (%r)" % (name, err))
        return name
    raise SystemExit("MUTATION SURVIVED: " + name)


SUB = {}


def recompute():
    a_t2 = A.check_theorem2()
    b_t2 = B.b3_theorem2()
    assert set(a_t2) == set(b_t2) and all(a_t2[k] == b_t2[k] for k in a_t2)
    a_t3 = A.check_theorem3()
    b_t3 = B.b4_theorem3()
    assert len(a_t3) == len(b_t3) == 3
    for x, y in zip(a_t3, b_t3):
        assert x == y, (x, y)
    a_p6 = A.check_prop6()
    assert a_p6 == B.b5_prop6()
    a_c7 = A.check_cor7()
    b_c7 = {G.name: B.b6_cor7(G) for G in (B.ZN(8), B.D8, B.F2k(3), B.ZN(9))}
    assert a_c7 == b_c7
    for k in A.RECORDS:
        A.RECORDS[k].clear()
    B.P5.clear()
    assert A.check_prop5() == B.b2_prop5() == 21
    assert A.RECORDS["prop5"] == B.P5  # the 21 exact counts, case by case
    # Theorem 1(4) and Proposition 4: recompute the cyclic-group instances with N^n <= 200000 by backtracking
    A.forbidden_checks()
    A.check_prop4()
    nf = np4 = 0
    cyc_f = [r for r in A.RECORDS["forbidden"] if r[0].startswith("Z")]
    cyc_p4 = [r for r in A.RECORDS["prop4"] if r[0].startswith("Z")]
    for gname, n, edges, cls, F, M, m1, m2 in cyc_f:
        if int(gname[1:]) ** n <= 200000:
            assert B.valid_stats(B.ZN(int(gname[1:])), n, edges, cls, F) == (M, m1, m2)
            nf += 1
    for gname, n, edges, cls, F, c in cyc_p4:
        if int(gname[1:]) ** n <= 200000:
            assert B.valid_stats(B.ZN(int(gname[1:])), n, edges, cls, F)[0] == c
            np4 += 1
    assert nf >= 4 and np4 >= 8, (nf, np4)
    nsg = 0
    for n, edges, cls, F, c in A.check_singletons():  # singleton factors (Theorem 3 reduction)
        assert B.valid_stats(B.ZN(7), n, edges, cls, F)[0] == c
        nsg += 1
    SUB.update(nf=nf, nf_tot=len(cyc_f), np4=np4, np4_tot=len(cyc_p4), nsg=nsg)
    return len(a_t2) + len(a_t3) + len(a_p6) + len(a_c7) + len(B.P5) + nf + np4 + nsg, nf, np4


def boundary():
    n = 0
    # Theorem 2 at q = 1/17 exactly
    tot, idl, q = A.thm2_two_component(A.Cyclic(578), [((0, 1, 2), 5), ((0, 3, 4), 11)], 5)
    assert q == Fraction(1, 17) and tot / idl >= A.exp_neg_upper(Fraction(18, 5) * q * q)
    n += 1
    # Corollary 7, second bound (exact total variation) at max p_a = N / (2(t-1)) exactly: N = 8, t = 3, p_max = 2
    tv = A.exact_tv_star(A.Cyclic(8))
    assert 2 * 2 * 2 == 8 and tv <= Fraction(2 * 1 * 2 * 4, 64)
    n += 1
    # Proposition 6 at N = 8: no solutions
    assert A.check_prop6()[0] == 0
    n += 1
    # Proposition 5 at t = 2 (two classes, two rods, distinct constants): N(N-2)
    for N in (5, 7, 9):
        assert A.prop5_formulas(N, 2)[0] == N * (N - 2)
    n += 1
    # Theorem 1(1) with one equation of arity t: N^(t-1) solutions (count only)
    for G in (A.S3, A.Cyclic(7)):
        for t in (3, 4):
            sols = A.solutions(G, list(range(t)), [(tuple(range(t)), (1, -1) + (1,) * (t - 2), (0,) * (t + 1))])
            assert len(sols) == G.N ** (t - 1)
    n += 1
    return n


def mutations():
    killed = []
    G5 = A.Cyclic(5)

    def m1():  # arity 2 is pairwise independent
        sols = A.solutions(G5, [0, 1], [((0, 1), (1, -1), (0, 0, 2))])
        pairs = {(s[0], s[1]) for s in sols}
        assert len(pairs) == 25, "MUTANT: arity 2 pairwise independent"
    killed.append(must_fail("arity-2 equation pairwise independent", m1))

    def m2():  # Berge cycle: pairwise independence without acyclicity
        edges = [((0, 1, 2), (1, 1, 1), (0, 0, 0, 1)), ((0, 1, 3), (1, 1, 1), (0, 0, 0, 3))]
        sols = A.solutions(G5, [0, 1, 2], [edges[0]])
        pairs = {}
        for s in sols:
            x = A.solve_last(G5, edges[1][2], [s[0], s[1]], (1, 1, 1))  # P3 from the second equation
            pairs[(s[2], x)] = pairs.get((s[2], x), 0) + 1
        assert len(sols) == 25 and len(pairs) == 5  # the real situation: only 5 supported pairs
        assert len(pairs) == 25, "MUTANT: pairs (P2, P3) not uniform on a Berge 2-cycle"
    killed.append(must_fail("pairwise independence on a Berge 2-cycle", m2))

    def m3():  # sign error in Proposition 5 (equal constants)
        N, t = 5, 3
        edges = [((0, 1, 2), (1, 1, 1), (0, 0, 0, 4)), ((3, 4, 5), (1, 1, 1), (0, 0, 0, 4))]
        c = A.forest_count(G5, 6, edges, [0, 1, 2, 0, 1, 2])
        assert c == N ** (t - 2) * ((N - 1) ** t - (-1) ** t * (N - 1)), "MUTANT: sign"
    killed.append(must_fail("Proposition 5 sign of the (N-1) term", m3))

    def m4():  # wrong exponent in the star count
        N, t = 5, 3
        edges = [((0, 1, 2), (1, 1, 1), (0, 0, 0, 4)), ((0, 3, 4), (1, 1, 1), (0, 0, 0, 3))]
        c = A.forest_count(G5, 5, edges, [0, 1, 2, 1, 2])
        assert c == N ** (t - 2) * ((N - 1) ** t - (-1) ** t), "MUTANT: star exponent"
    killed.append(must_fail("Proposition 5 star exponent", m4))

    def m5():  # exact mirror bound (factor 1), t = 3, equal constants
        edges = [((0, 1, 2), (1, 1, 1), (0, 0, 0, 4)), ((3, 4, 5), (1, 1, 1), (0, 0, 0, 4))]
        assert A.forest_count(G5, 6, edges, [0, 1, 2] * 2) >= A.ideal(5, [0, 1, 2] * 2, 2), "MUTANT: exact t=3"
    killed.append(must_fail("exact mirror bound at t = 3", m5))

    def m6():  # exact mirror bound (factor 1), t = 4, distinct constants
        edges = [((0, 1, 2, 3), (1,) * 4, (0, 0, 0, 0, 4)), ((4, 5, 6, 7), (1,) * 4, (0, 0, 0, 0, 3))]
        assert A.forest_count(G5, 8, edges, [0, 1, 2, 3] * 2) >= A.ideal(5, [0, 1, 2, 3] * 2, 2), "MUTANT: exact t=4"
    killed.append(must_fail("exact mirror bound at t = 4", m6))

    def m7():  # Proposition 6 with N - 7
        from itertools import permutations
        N = 16
        trip = [p for p in permutations(range(N), 3) if p[0] ^ p[1] ^ p[2] == 3]
        cnt = sum(1 for a in trip for b in trip if set(a).isdisjoint(b))
        assert cnt == (N - 1) * (N - 2) * (N - 4) * (N - 7), "MUTANT: N-7"
    killed.append(must_fail("Proposition 6 with (N-7)", m7))

    def m8():  # Theorem 2 with the sign of the exponent reversed
        tot, idl, q = A.thm2_two_component(A.Cyclic(578), [((0, 1, 2), 5), ((0, 3, 4), 11)], 5)
        assert tot / idl >= 1 + Fraction(18, 5) * q * q, "MUTANT: exp(+3.6q^2)"
    killed.append(must_fail("Theorem 2 with exp(+3.6 q^2)", m8))

    def m9():  # Theorem 3 without the loss term
        G = A.Cyclic(401)
        e1 = ((-1, 1, 1), (1, 0, 0, 0))
        e2 = ((1, 1, 1), (0, 0, 0, 0))
        F = [set(range(40)), set(range(60, 140, 3)), set(range(300, 320))]
        ZF, gamma, bs, kt, su = A.theorem3_instance(G, e1, e2, (0, 1, 2), (1, 2, 0), F)
        assert ZF >= bs * (1 + Fraction(13, 15) * gamma), "MUTANT: no loss term"
    killed.append(must_fail("Theorem 3 without the loss term", m9))

    def m10():  # Corollary 7 bound replaced by 1/N^2
        tv = A.exact_tv_star(A.Cyclic(8))
        assert tv <= Fraction(1, 8 ** 2), "MUTANT: TV <= 1/N^2"
    killed.append(must_fail("Corollary 7 bound replaced by 1/N^2", m10))

    def m11():  # Proposition 4 bound ignoring the forbidden values
        G = A.Cyclic(7)
        n, shape = A.SHAPES["star3x2"]
        cls = [0, 1, 2, 1, 2]
        edges = A.rand_edges(G, shape, None, A.LCG(99))
        F = [set(range(3)), set(range(3)), set(range(3))]
        c = A.forest_count(G, n, edges, cls, F)
        assert c >= A.prop4_bound(7, n, edges, cls, None), "MUTANT: Prop 4 without F"
    killed.append(must_fail("Proposition 4 ignoring forbidden values", m11))

    def m12():  # count of distinct triples with given XOR is (N)_3/N + 1
        from itertools import permutations
        assert sum(1 for p in permutations(range(8), 3) if p[0] ^ p[1] ^ p[2] == 5) == 7 * 6 + 1, "MUTANT: +1"
    killed.append(must_fail("triple count (N)_3/N + 1", m12))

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
    rc, nf, np4 = recompute()
    bd = boundary()
    killed = mutations()
    ok = optimized_refused()
    print("STRESS_OK: %d exact cross-checks (Method A = Method B; Theorem 1(4) %d of %d cyclic cases, Proposition 4 %d of %d "
          "cyclic cases, %d singleton counts), %d boundary cases, %d mutations rejected, -O refused by %d scripts."
          % (rc, SUB["nf"], SUB["nf_tot"], SUB["np4"], SUB["np4_tot"], SUB["nsg"], bd, len(killed), ok))


if __name__ == "__main__":
    main()
