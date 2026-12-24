"""Exact checks for Theorem 1 (fixed full-rank starts, threshold r^(d-1)).

1. Whole-mode ALS updates in exact rational arithmetic from fixed full-column-rank starts
   (random, shared across modes, and coordinate starts) on integer targets.  Each update is
   computed from the contraction form of the normal equations (2.1) and compared with the
   dense unfolded least-squares normal equations built from the explicit Khatri-Rao design.
2. Formula (3.1): the coefficient matrices P_i obtained from Grams and cross-products alone
   reproduce every installed factor A_i P_i up to the last new mode.
3. Threshold: at k = r^(d-1) the update that first completes a visit to every mode fits
   exactly and the fit stays exact; at k = r^(d-1) - 1 every design Gram is invertible and the
   residual stays positive along every tested word.
4. Lemma 6: the Fourier tensor equals the indicator of index tuples summing to 0 mod r
   (exact arithmetic in Q(omega)); from k coordinate-vector columns on its support, every
   update keeps the columns, every design Gram is the identity and the residual is r^(d-1)-k.
"""
from fractions import Fraction
from itertools import product, combinations
import random, sys

from exact import matmul, transpose, hadamard, rank, solve_right, randmat, tensor_from_factors

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def contract_rhs(T, dims, factors, i):
    """RHS of (2.1) for mode i: n_i x k matrix, entry (a, s) = sum T[idx] prod_{j!=i} factors[j][idx_j][s]."""
    k = len(factors[(i + 1) % len(dims)][0])
    R = [[Fraction(0)] * k for _ in range(dims[i])]
    for idx, v in T.items():
        if v == 0:
            continue
        a = idx[i]
        for s in range(k):
            p = v
            for j, t in enumerate(idx):
                if j != i:
                    p *= factors[j][t][s]
                    if p == 0:
                        break
            if p:
                R[a][s] += p
    return R


def gram_design(factors, i):
    H = None
    for j, Fm in enumerate(factors):
        if j == i:
            continue
        G = matmul(transpose(Fm), Fm)
        H = G if H is None else hadamard(H, G)
    return H


def dense_update(T, dims, factors, i):
    """Unfold T in mode i, build the Khatri-Rao design explicitly, form the normal equations."""
    others = [j for j in range(len(dims)) if j != i]
    k = len(factors[others[0]][0])
    rows = list(product(*[range(dims[j]) for j in others]))
    Dm = [[Fraction(1)] * k for _ in rows]
    for r_, idx in enumerate(rows):
        for s in range(k):
            p = Fraction(1)
            for j, t in zip(others, idx):
                p *= factors[j][t][s]
            Dm[r_][s] = p
    Unf = []
    for a in range(dims[i]):
        row = []
        for idx in rows:
            full = list(idx)
            full.insert(i, a)
            row.append(T[tuple(full)])
        Unf.append(row)
    H = matmul(transpose(Dm), Dm)
    R = matmul(Unf, Dm)
    return H, R


def residual(T, factors):
    fit, _ = tensor_from_factors(factors)
    return sum((T[idx] - fit[idx]) ** 2 for idx in T)


def had_all(mats):
    H = None
    for M in mats:
        H = M if H is None else hadamard(H, M)
    return H


def residual_factored(true, factors):
    """||T - fit||^2 from small Gram and cross-product matrices only."""
    d = len(true)
    tt = had_all([matmul(transpose(A), A) for A in true])
    tf = had_all([matmul(transpose(A), Fm) for A, Fm in zip(true, factors)])
    ff = had_all([matmul(transpose(Fm), Fm) for Fm in factors])
    s = lambda M: sum((x for row in M for x in row), Fraction(0))
    return s(tt) - 2 * s(tf) + s(ff)


def rhs_factored(true, factors, i):
    C = had_all([matmul(transpose(true[j]), factors[j]) for j in range(len(true)) if j != i])
    return matmul(true[i], C)


def run_word(T, dims, true, start, word, check_dense, check_formula):
    d = len(dims)
    r = len(true[0][0])
    k = len(start[0][0])
    factors = [[row[:] for row in Fm] for Fm in start]
    visited = []
    P = {}
    G = [matmul(transpose(A), A) for A in true]
    W = [matmul(transpose(A), L) for A, L in zip(true, start)]
    Fst = [matmul(transpose(L), L) for L in start]
    out = []
    for step, ch in enumerate(word):
        i = int(ch) - 1
        H = gram_design(factors, i)
        R = rhs_factored(true, factors, i)
        if check_dense:
            assert contract_rhs(T, dims, factors, i) == R, "tensor contraction and factored right side disagree"
            H2, R2 = dense_update(T, dims, factors, i)
            assert H2 == H and R2 == R, "contraction and dense normal equations disagree"
        X = solve_right(H, R)
        if X is None:
            # a tie: only allowed once the fit is already exact, where the current factor is a minimizer
            if out and out[-1][0] == "ok" and out[-1][1] == 0:
                out.append(("ok", Fraction(0), True))
                continue
            out.append(("singular", None))
            return out
        # formula (3.1): whenever the design Gram is invertible
        if check_formula:
            Unum = None
            Hden = None
            for j in range(d):
                if j == i:
                    continue
                if j in visited:
                    Uj = matmul(G[j], P[j])
                    Hj = matmul(transpose(P[j]), Uj)
                else:
                    Uj, Hj = W[j], Fst[j]
                Unum = Uj if Unum is None else hadamard(Unum, Uj)
                Hden = Hj if Hden is None else hadamard(Hden, Hj)
            Pi = solve_right(Hden, Unum)
            assert Pi is not None
            assert matmul(true[i], Pi) == X, "formula (3.1) does not reproduce the update"
            P[i] = Pi
        factors[i] = X
        if i not in visited:
            visited.append(i)
        res = residual_factored(true, factors)
        if check_dense:
            assert residual(T, factors) == res, "dense and factored residuals disagree"
        out.append(("ok", res, len(visited) == d))
    return out


PRIME = (1 << 61) - 1


def mmul(X, Y):
    m = len(Y[0])
    return [[sum(a * Y[t][j] for t, a in enumerate(row)) % PRIME for j in range(m)] for row in X]


def mT(X):
    return [list(c) for c in zip(*X)]


def mhad(X, Y):
    return [[a * b % PRIME for a, b in zip(r1, r2)] for r1, r2 in zip(X, Y)]


def mhad_all(mats):
    H = None
    for M in mats:
        H = M if H is None else mhad(H, M)
    return H


def msolve_right(H, R):
    k = len(H)
    A = [r[:] for r in mT(H)]
    B = [r[:] for r in mT(R)]
    for c in range(k):
        piv = next((i for i in range(c, k) if A[i][c] % PRIME), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        B[c], B[piv] = B[piv], B[c]
        inv = pow(A[c][c], PRIME - 2, PRIME)
        A[c] = [x * inv % PRIME for x in A[c]]
        B[c] = [x * inv % PRIME for x in B[c]]
        for i in range(k):
            if i != c and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % PRIME for x, y in zip(A[i], A[c])]
                B[i] = [(x - f * y) % PRIME for x, y in zip(B[i], B[c])]
    return mT(B)


def mrank(M):
    A = [r[:] for r in M]
    rk = 0
    for c in range(len(A[0])):
        piv = next((i for i in range(rk, len(A)) if A[i][c] % PRIME), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], PRIME - 2, PRIME)
        for i in range(rk + 1, len(A)):
            if A[i][c]:
                f = A[i][c] * inv % PRIME
                A[i] = [(x - f * y) % PRIME for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


def run_word_mod(true, start, word):
    """Same trajectory modulo PRIME: residual (as a residue) and invertibility of every design Gram."""
    d = len(true)
    factors = [[row[:] for row in Fm] for Fm in start]
    s = lambda M: sum(x for row in M for x in row) % PRIME
    tt = s(mhad_all([mmul(mT(A), A) for A in true]))
    out = []
    for ch in word:
        i = int(ch) - 1
        H = mhad_all([mmul(mT(factors[j]), factors[j]) for j in range(d) if j != i])
        R = mmul(true[i], mhad_all([mmul(mT(true[j]), factors[j]) for j in range(d) if j != i]))
        X = msolve_right(H, R)
        if X is None:
            if out and out[-1][1] == 0:
                out.append(("ok", 0))
                continue
            out.append(("singular", None))
            return out
        factors[i] = X
        tf = s(mhad_all([mmul(mT(A), Fm) for A, Fm in zip(true, factors)]))
        ff = s(mhad_all([mmul(mT(Fm), Fm) for Fm in factors]))
        out.append(("ok", (tt - 2 * tf + ff) % PRIME))
    return out


def first_full_visit(word, d):
    seen = set()
    for t, ch in enumerate(word):
        seen.add(ch)
        if len(seen) == d:
            return t
    return None


def threshold_checks(rng):
    """Exact rational runs for (d, r) = (3, 2) with dense comparisons; modular runs for all cases."""
    cases = [(3, 2), (3, 3), (4, 2), (4, 3)]
    words = {3: ["123", "1213", "2131", "3312", "12312", "21321", "123123"],
             4: ["1234", "12134", "4321", "21431", "12341234"]}
    nrat = nmod = ndense = 0
    for d, r in cases:
        N = r ** (d - 1)
        for k in (N - 1, N):
            n = k + r
            # integer targets from a wide range stand in for generic (smoothed) factors; small ranges
            # occasionally hit the measure-zero exceptional set (seen at (d, r, k) = (4, 2, 7))
            true = [randmat(rng, n, r, -10 ** 6, 10 ** 6) for _ in range(d)]
            base = randmat(rng, n, k, -5, 5)
            coord = [[Fraction(1 if a == s else 0) for s in range(k)] for a in range(n)]
            starts = {
                "random": [randmat(rng, n, k, -5, 5) for _ in range(d)],
                "shared": [base for _ in range(d)],
                "coordinate": [coord for _ in range(d)],
            }
            T = tensor_from_factors(true)[0] if (d, r) == (3, 2) else None
            for name, st in starts.items():
                assert all(rank(L) == k for L in st)
                for w in words[d]:
                    t0 = first_full_visit(w, d)
                    outs = []
                    if (d, r) == (3, 2) and len(w) <= 4:
                        outs.append(run_word(T, [n] * d, true, st, w, check_dense=True, check_formula=True))
                        nrat += 1
                        ndense += 1
                    trueM = [[[int(x) % PRIME for x in row] for row in A] for A in true]
                    stM = [[[int(x) % PRIME for x in row] for row in L] for L in st]
                    outs.append(run_word_mod(trueM, stM, w))
                    nmod += 1
                    for out in outs:
                        assert len(out) == len(w), ("stopped early", d, r, k, name, w, out[-1][0])
                        for t, rec in enumerate(out):
                            assert rec[0] == "ok", ("singular Gram", d, r, k, name, w, t)
                            if k < N or t < t0:
                                assert rec[1] != 0, ("exact fit too early or below threshold", d, r, k, name, w, t)
                            else:
                                assert rec[1] == 0, ("no exact fit at threshold", d, r, k, name, w, t)
    return nrat, nmod, ndense


# ---------- Lemma 6: Fourier witness ----------

def cyclo_poly(r):
    """Coefficients (low to high) of the r-th cyclotomic polynomial, by exact division."""
    def pdiv(a, b):
        a = a[:]
        q = [0] * (len(a) - len(b) + 1)
        while len(a) >= len(b) and any(a):
            c = a[-1] // b[-1]
            sh = len(a) - len(b)
            q[sh] = c
            for i, bi in enumerate(b):
                a[sh + i] -= c * bi
            while a and a[-1] == 0:
                a.pop()
        assert not any(a)
        return q
    num = [-1] + [0] * (r - 1) + [1]
    for dd in range(1, r):
        if r % dd == 0:
            num = pdiv(num, cyclo_poly(dd))
    return num


def fourier_tensor_is_indicator(d, r):
    """(1/r) sum_a omega^(a*S) reduced modulo Phi_r equals [S = 0 mod r] for every residue S."""
    phi = cyclo_poly(r)
    deg = len(phi) - 1

    def reduce(c):
        c = c[:]
        for e in range(len(c) - 1, deg - 1, -1):
            if c[e]:
                f = c[e]
                for i, pi in enumerate(phi):
                    c[e - deg + i] -= f * pi
        return c[:deg]

    for S in range(r):
        c = [Fraction(0)] * r
        for a in range(r):
            c[(a * S) % r] += Fraction(1, r)
        red = reduce(c)
        want = [Fraction(1 if S == 0 else 0)] + [Fraction(0)] * (deg - 1)
        assert red == want, ("Fourier sum", r, S)
    # entries of the order-d tensor depend only on the index sum mod r
    return True


def fourier_witness(d, r, k, rng, word):
    N = r ** (d - 1)
    support = [idx for idx in product(range(r), repeat=d) if sum(idx) % r == 0]
    assert len(support) == N
    T = {idx: Fraction(1 if sum(idx) % r == 0 else 0) for idx in product(range(r), repeat=d)}
    dims = [r] * d
    chosen = rng.sample(support, k)
    # any d-1 coordinates determine a support tuple
    for drop in range(d):
        keys = [tuple(t[j] for j in range(d) if j != drop) for t in chosen]
        assert len(set(keys)) == k
    factors = [[[Fraction(1 if chosen[s][j] == a else 0) for s in range(k)] for a in range(r)] for j in range(d)]
    for ch in word:
        i = int(ch) - 1
        H = gram_design(factors, i)
        assert H == [[Fraction(1 if a == b else 0) for b in range(k)] for a in range(k)], "design Gram is not the identity"
        X = solve_right(H, contract_rhs(T, dims, factors, i))
        assert X == factors[i], "update moved a witness column"
        factors[i] = X
    res = residual(T, factors)
    assert res == N - k, (res, N - k)
    return True


def main():
    rng = random.Random(20261224)
    nrat, nmod, ndense = threshold_checks(rng)
    nwords = nrat + nmod
    nf = 0
    for d in (3, 4):
        for r in (2, 3, 4, 5):
            fourier_tensor_is_indicator(d, r)
            N = r ** (d - 1)
            if N > 125:
                continue
            for k in sorted({1, N // 2, N - 1}):
                for word in ("123" if d == 3 else "1234", "2132" if d == 3 else "21432"):
                    fourier_witness(d, r, k, rng, word)
                    nf += 1
    print("threshold runs: %d exact rational (all with dense normal equations and formula (3.1)), %d modulo 2^61-1" % (nrat, nmod))
    print("Fourier witness cases: %d" % nf)
    print("Theorem 1 checks passed: %d words at and below r^(d-1), %d Fourier witness cases" % (nwords, nf))


if __name__ == "__main__":
    main()
