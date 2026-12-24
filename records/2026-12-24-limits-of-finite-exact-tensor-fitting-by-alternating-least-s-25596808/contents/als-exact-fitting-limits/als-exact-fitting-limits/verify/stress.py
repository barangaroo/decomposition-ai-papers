"""Stress tests: an independent second implementation of the exact ALS update, boundary cases,
and mutated statements that the checks must reject.  Refuses to run under python -O."""
from fractions import Fraction
from itertools import product
import random

import sympy as sp

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")

from exact import rank, randmat, tensor_from_factors, matmul, transpose, solve_right
import check_fixed_start as cf
import check_structure as cs
import check_bounds as cb


def sympy_update(T, dims, factors, i):
    """Second implementation: least squares on the explicit unfolding with SymPy's exact solver."""
    others = [j for j in range(len(dims)) if j != i]
    k = len(factors[others[0]][0])
    rows = list(product(*[range(dims[j]) for j in others]))
    Dm = sp.Matrix([[sp.prod([sp.Rational(factors[j][t][s]) for j, t in zip(others, idx)]) for s in range(k)] for idx in rows])
    Unf = sp.Matrix([[sp.Rational(T[tuple(list(idx[:i]) + [a] + list(idx[i:]))]) for idx in rows] for a in range(dims[i])])
    # minimize ||Unf - X Dm^T||: X^T solves (Dm^T Dm) X^T = Dm^T Unf^T
    G = Dm.T * Dm
    if G.det() == 0:
        return None
    Xt = G.LUsolve(Dm.T * Unf.T)
    return [[Fraction(int(sp.fraction(x)[0]), int(sp.fraction(x)[1])) for x in row] for row in Xt.T.tolist()]


def independent_trajectories(rng):
    n_ok = 0
    for k in (3, 4):
        d, r, n = 3, 2, k + 2
        true = [randmat(rng, n, r, -10 ** 6, 10 ** 6) for _ in range(d)]
        T, dims = tensor_from_factors(true)
        start = [randmat(rng, n, k, -5, 5) for _ in range(d)]
        f1 = [[row[:] for row in Fm] for Fm in start]
        for ch in "1231":
            i = int(ch) - 1
            X1 = solve_right(cf.gram_design(f1, i), cf.rhs_factored(true, f1, i))
            X2 = sympy_update(T, dims, f1, i)
            if X1 is None:
                assert X2 is None
                break
            assert X1 == X2, "two implementations disagree"
            f1[i] = X1
            n_ok += 1
    return n_ok


def expect_failure(fn, label):
    try:
        fn()
    except AssertionError:
        return label
    raise SystemExit("mutation not rejected: " + label)


def main():
    rng = random.Random(99)
    rejected = []
    n_ind = independent_trajectories(rng)

    # 1. formula (3.1) without the Gram inverse
    def m1():
        d, r, k = 3, 2, 3
        n = k + r
        true = [randmat(rng, n, r, -50, 50) for _ in range(d)]
        L = [randmat(rng, n, k, -5, 5) for _ in range(d)]
        X = solve_right(cf.gram_design(L, 0), cf.rhs_factored(true, L, 0))
        W = [matmul(transpose(A), Li) for A, Li in zip(true, L)]
        assert matmul(true[0], cf.hadamard(W[1], W[2])) == X
    rejected.append(expect_failure(m1, "formula (3.1) without the design Gram inverse"))

    # 2. claimed exact fit just below the threshold
    def m2():
        d, r = 3, 3
        k = r ** (d - 1) - 1
        n = k + r
        true = [[[rng.randint(-10 ** 6, 10 ** 6) % cf.PRIME for _ in range(r)] for _ in range(n)] for _ in range(d)]
        st = [[[rng.randint(-5, 5) % cf.PRIME for _ in range(k)] for _ in range(n)] for _ in range(d)]
        out = cf.run_word_mod(true, st, "123")
        assert out[-1][1] == 0
    rejected.append(expect_failure(m2, "exact fit at k = r^(d-1) - 1"))

    # 3. Lemma 9 with the bound floor(p^2/4)
    def m3():
        n = 2
        D = [[Fraction(1 if mono == c else 0) for c in range(4)] for mono in range(4)]
        p = cs.jacobian_rank(D, n, rng)
        assert rank(D) <= p ** 2 // 4
    rejected.append(expect_failure(m3, "Lemma 9 with floor(p^2/4)"))

    # 4. Lemma 19 without the factor 1/2
    def m4():
        r, s = 4, 4
        qs = [[Fraction(1 if a == j else 0) for a in range(r)] for j in range(s)]
        Vs = [[[Fraction(1 if a == (j ^ 1) else 0) for a in range(r)]] for j in range(s)]
        assert cb.constraint_rank(Vs, qs, r) >= s
    rejected.append(expect_failure(m4, "Lemma 19 without the factor 1/2"))

    # 5. Theorem 2 endpoints without Lemma 11
    def m5():
        assert cb.theorem2_endpoints(rmax=50, drop_lemma11=True) == []
    rejected.append(expect_failure(m5, "Theorem 2 endpoints without Lemma 11"))
    assert (5, 5, 9) in cb.theorem2_endpoints(rmax=50, drop_lemma11=True)

    # 6. rigidity identity tested at only r points
    P, Q, U, poles, nodes = cs.decomposition(5, rng)
    def m6():
        assert len(cs.check_rigidity(P, 5, npoints=5)) == 1
    rejected.append(expect_failure(m6, "Lemma 8 with r instead of 2r-1 points"))

    # 7. one perturbed entry of an exact decomposition
    def m7():
        P2 = [row[:] for row in P]
        P2[0][0] += 1
        for i, j, l in product(range(5), repeat=3):
            val = sum(P2[i][s] * Q[j][s] * U[l][s] for s in range(9))
            assert val == (1 if i == j == l else 0)
    rejected.append(expect_failure(m7, "perturbed entry in (4.1)"))
    P3 = [row[:] for row in P]
    P3[0][0] += 1
    assert rank([[1 / x for x in row] for row in P3]) == 3

    # 8. Theorem 3 bound claimed at r = 36
    def m8():
        assert not cb.theorem3_cases(36)
    rejected.append(expect_failure(m8, "Theorem 3 at r = 36"))

    # 9. Theorem 4 numerical chain claimed at r = 100000
    def m9():
        cb.check_theorem4(100000)
    rejected.append(expect_failure(m9, "Theorem 4 inequalities at r = 100000"))

    # 10. Fourier witness with a tuple outside the support
    def m10():
        d, r, k = 3, 3, 2
        T = {idx: Fraction(1 if sum(idx) % r == 0 else 0) for idx in product(range(r), repeat=d)}
        chosen = [(0, 0, 0), (0, 0, 1)]
        factors = [[[Fraction(1 if chosen[s][j] == a else 0) for s in range(k)] for a in range(r)] for j in range(d)]
        X = solve_right(cf.gram_design(factors, 0), cf.contract_rhs(T, [r] * d, factors, 0))
        assert X == factors[0]
    rejected.append(expect_failure(m10, "Fourier witness off the support"))

    # boundary: at k = r^(d-1) the residual after the first full visit is exactly zero (rational run)
    d, r, k = 3, 2, 4
    n = k + r
    true = [randmat(rng, n, r, -10 ** 6, 10 ** 6) for _ in range(d)]
    T, dims = tensor_from_factors(true)
    out = cf.run_word(T, dims, true, [randmat(rng, n, k, -5, 5) for _ in range(d)], "1213", True, True)
    assert [rec[1] == 0 for rec in out] == [False, False, False, True]

    print("independent second implementation agreed on %d exact updates" % n_ind)
    for lab in rejected:
        print("rejected:", lab)
    print("stress: %d mutations rejected, second implementation agrees on %d updates, boundary cases pass" % (len(rejected), n_ind))


if __name__ == "__main__":
    main()
