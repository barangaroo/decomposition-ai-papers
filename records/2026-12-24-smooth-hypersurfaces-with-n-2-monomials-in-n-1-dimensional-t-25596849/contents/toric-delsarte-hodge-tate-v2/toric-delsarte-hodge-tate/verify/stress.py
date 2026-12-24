#!/usr/bin/env python3
"""
Stress tests for the paper (independent of verify_toric_delsarte.py: pure Python integers, no SymPy,
no Groebner bases, no code shared with the verifier).  Every check asserts.

  A. Lattice invariants by Smith normal form: |det A|, m_A = exp(Z^N / A^T Z^N) and
     m(X) = exp(M / M') for the eight Delsarte matrices of Table 2, recomputed by integer row and
     column operations, and compared with the values printed in the paper; the exponent m(Y) of the
     triple-cover example of Corollary 4.3 (expected 33 = m_A).
  B. Proposition 4.1 by integer exponent arithmetic: B0 = m * adj(A) / det(A), the row sums m/d of B0,
     the equal row sums of the shifted B, and sum_j A_ij B_jk = m delta_ik + d mu_k.
  C. The local statement behind Theorem 1, by brute force over finite fields: for random charts
     (exponent columns c_1..c_a in Z_{>=0}^d whose d x d minors have gcd 1, i.e. a surjective lattice map),
     every face I of the chart and every prime p not dividing m, there is no point of the open stratum
     over F_p (and over F_{p^2} for a <= 2) where G and all t_l dG/dt_l vanish.
     Boundary cases that must FAIL: p | m, and a lattice map of index p in characteristic p.
  D. The integer right inverse used in (*) of Theorem 1: for random surjective augmented exponent
     matrices an integer R with C~ R = I is constructed by column operations and checked.
  E. Lean source scan: no sorry, admit, native_decide or new axiom in lean/ToricFermatBridge.lean.
  F. Mutations of A-D are rejected.

The brute-force check C only sees points defined over F_p or F_{p^2}; it is a stress test, not a proof.
"""
import os
import random
import sys
from itertools import combinations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(20261224)


# ---------- A. Smith normal form ----------
def smith_diagonal(M):
    """Invariant factors (nonzero) of an integer matrix by elementary row/column operations."""
    A = [row[:] for row in M]
    r, c = len(A), len(A[0])
    diag = []
    t = 0
    while t < min(r, c):
        piv = None
        for i in range(t, r):
            for j in range(t, c):
                if A[i][j] != 0 and (piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]])):
                    piv = (i, j)
        if piv is None:
            break
        i, j = piv
        A[t], A[i] = A[i], A[t]
        for row in A:
            row[t], row[j] = row[j], row[t]
        done = False
        while not done:
            done = True
            for i in range(t + 1, r):
                q = A[i][t] // A[t][t]
                if q:
                    A[i] = [x - q * y for x, y in zip(A[i], A[t])]
                if A[i][t] != 0:
                    A[t], A[i] = A[i], A[t]
                    done = False
            for j in range(t + 1, c):
                q = A[t][j] // A[t][t]
                if q:
                    for row in A:
                        row[j] -= q * row[t]
                if A[t][j] != 0:
                    for row in A:
                        row[t], row[j] = row[j], row[t]
                    done = False
            if done:
                bad = [(i, j) for i in range(t + 1, r) for j in range(t + 1, c) if A[i][j] % A[t][t]]
                if bad:
                    i, _ = bad[0]
                    A[t] = [x + y for x, y in zip(A[t], A[i])]
                    done = False
        diag.append(abs(A[t][t]))
        t += 1
    for k in range(len(diag) - 1):
        assert diag[k + 1] % diag[k] == 0
    return diag


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    return sum((-1) ** j * M[0][j] * det([row[:j] + row[j + 1:] for row in M[1:]]) for j in range(n) if M[0][j])


def invariants(A):
    N = len(A)
    At = [list(col) for col in zip(*A)]
    dA = abs(det(A))
    sd = smith_diagonal(At)
    assert len(sd) == N and eval_prod(sd) == dA
    mA = sd[-1]
    # M = {w in Z^N : sum w = 0} with coordinates (w_1..w_{N-1}); M' spanned by u_i - u_0 (rows of A)
    D = [[A[i][k] - A[0][k] for k in range(1, N)] for i in range(1, N)]
    sdm = smith_diagonal(D)
    assert len(sdm) == N - 1
    return dA, mA, sdm[-1]


def eval_prod(xs):
    p = 1
    for x in xs:
        p *= x
    return p


CASES = {  # name: (A, |det A|, m_A, m(X)) as printed in Table 2 of the paper
    "Klein cubic surface": ([[2, 1, 0, 0], [0, 2, 1, 0], [0, 0, 2, 1], [1, 0, 0, 2]], 15, 15, 5),
    "Chain-Fermat cubic surface": ([[3, 0, 0, 0], [0, 2, 1, 0], [0, 0, 2, 1], [0, 0, 0, 3]], 36, 12, 12),
    "Klein quartic K3 surface": ([[3, 1, 0, 0], [0, 3, 1, 0], [0, 0, 3, 1], [1, 0, 0, 3]], 80, 80, 20),
    "Berglund-Huebsch cubic 3-fold": ([[2, 1, 0, 0, 0], [0, 2, 1, 0, 0], [0, 0, 3, 0, 0], [0, 0, 0, 2, 1], [0, 0, 0, 0, 3]], 72, 12, 12),
    "Klein quintic 3-fold": ([[4, 1, 0, 0, 0], [0, 4, 1, 0, 0], [0, 0, 4, 1, 0], [0, 0, 0, 4, 1], [1, 0, 0, 0, 4]], 1025, 1025, 205),
    "Klein quartic 4-fold": ([[3, 1, 0, 0, 0, 0], [0, 3, 1, 0, 0, 0], [0, 0, 3, 1, 0, 0], [0, 0, 0, 3, 1, 0], [0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 0, 3]], 728, 728, 182),
    "Berglund-Huebsch chain+chain 4-fold": ([[3, 1, 0, 0, 0, 0], [0, 3, 1, 0, 0, 0], [0, 0, 4, 0, 0, 0], [0, 0, 0, 3, 1, 0], [0, 0, 0, 0, 3, 1], [0, 0, 0, 0, 0, 4]], 1296, 36, 36),
    "Fermat 4-fold of degree 15": ([[15 if i == j else 0 for j in range(6)] for i in range(6)], 15 ** 6, 15, 15),
}
TRIPLE = [[2, 1, 0, 0, 0, 0], [0, 2, 1, 0, 0, 0], [0, 0, 2, 1, 0, 0], [0, 0, 0, 2, 1, 0], [1, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 3]]


def check_A(cases):
    for name, (A, dA, mA, mX) in cases.items():
        got = invariants(A)
        assert got == (dA, mA, mX), f"{name}: Smith invariants {got} != paper {(dA, mA, mX)}"
        assert mA % mX == 0 and dA % mA == 0
    _, mA_t, mY = invariants(TRIPLE)
    assert mY == 33 and mA_t % mY == 0, (mA_t, mY)
    return len(cases)


# ---------- B. Proposition 4.1 ----------
def adjugate(A):
    n = len(A)
    return [[(-1) ** (i + j) * det([r[:i] + r[i + 1:] for k, r in enumerate(A) if k != j]) for j in range(n)] for i in range(n)]


def check_B(cases):
    for name, (A, _, mA, _) in cases.items():
        N = len(A)
        d = sum(A[0])
        assert all(sum(r) == d for r in A)
        dA = det(A)
        adj = adjugate(A)
        assert all((mA * x) % dA == 0 for row in adj for x in row), name
        B0 = [[mA * x // dA for x in row] for row in adj]
        for i in range(N):
            for k in range(N):
                assert sum(A[i][j] * B0[j][k] for j in range(N)) == (mA if i == k else 0), name
        assert mA % d == 0 and all(sum(r) == mA // d for r in B0), name
        mu = [max(0, -min(B0[j][k] for j in range(N))) for k in range(N)]
        B = [[B0[j][k] + mu[k] for k in range(N)] for j in range(N)]
        assert len({sum(r) for r in B}) == 1 and sum(B[0]) == mA // d + sum(mu), name
        for i in range(N):
            for k in range(N):
                assert sum(A[i][j] * B[j][k] for j in range(N)) == mA * (i == k) + d * mu[k], name
    return len(cases)


# ---------- C. brute-force Theorem 1 charts ----------
class Fq:
    """F_p (k=1) or F_{p^2} = F_p[w]/(w^2 - nr) (k=2), elements as pairs (a, b)."""

    def __init__(self, p, k):
        self.p, self.k = p, k
        self.nr = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1) if (k == 2 and p > 2) else None
        if k == 2 and p == 2:
            self.nr = None  # F_4 = F_2[w]/(w^2 + w + 1)

    def elems(self):
        if self.k == 1:
            return [(a, 0) for a in range(self.p)]
        return [(a, b) for a in range(self.p) for b in range(self.p)]

    def mul(self, x, y):
        p = self.p
        if self.k == 1:
            return (x[0] * y[0] % p, 0)
        a, b = x
        c, e = y
        if p == 2:  # w^2 = w + 1
            return ((a * c + b * e) % 2, (a * e + b * c + b * e) % 2)
        return ((a * c + self.nr * b * e) % p, (a * e + b * c) % p)

    def pw(self, x, n):
        r = (1, 0)
        while n:
            if n & 1:
                r = self.mul(r, x)
            x = self.mul(x, x)
            n >>= 1
        return r


def singular_point(C, m, F, I):
    """C: list of rows (one per i != i0) of exponents c_{ir}, r in range(a); row i0 is implicit zero.
    Returns a point of the open stratum {t_r = 0 (r in I), t_l != 0 (l not in I)} over F where
    G = 1 + sum_{i in S} prod_l t_l^{m c_il} and all t_l dG/dt_l vanish, or None."""
    a = len(C[0])
    free = [l for l in range(a) if l not in I]
    S = [row for row in C if all(row[r] == 0 for r in I)]
    p = F.p
    nz = [x for x in F.elems() if x != (0, 0)]
    if not free:
        return () if (1 + len(S)) % p == 0 else None
    for pt in product(nz, repeat=len(free)):
        G = (1, 0)
        dG = [(0, 0)] * len(free)
        for row in S:
            mon = (1, 0)
            for l, x in zip(free, pt):
                mon = F.mul(mon, F.pw(x, m * row[l]))
            G = ((G[0] + mon[0]) % p, (G[1] + mon[1]) % p)
            for k, l in enumerate(free):
                cf = m * row[l] % p
                dG[k] = ((dG[k][0] + cf * mon[0]) % p, (dG[k][1] + cf * mon[1]) % p)
        if G == (0, 0) and all(v == (0, 0) for v in dG):
            return pt
    return None


def chart_smooth(C, m, p, k, I):
    assert singular_point(C, m, Fq(p, k), I) is None
    return 1


def minors_gcd(C):
    d, a = len(C), len(C[0])
    g = 0
    for cols in combinations(range(a), d):
        g = gcd(g, det([[C[i][j] for j in cols] for i in range(d)]))
    return abs(g)


def random_chart(d, a, top=3):
    while True:
        C = [[random.randint(0, top) for _ in range(a)] for _ in range(d)]
        if minors_gcd(C) == 1:
            return C


def check_C(trials):
    tested = 0
    for (d, a, k, primes) in trials:
        for _ in range(15):
            C = random_chart(d, a)
            m = random.choice([2, 3, 4, 5, 6])
            for p in primes:
                if m % p == 0:
                    continue
                F = Fq(p, k)
                for s in range(a + 1):
                    for I in combinations(range(a), s):
                        pt = singular_point(C, m, F, I)
                        assert pt is None, f"Theorem 1 chart test failed: C={C}, m={m}, p={p}, k={k}, I={I}, point={pt}"
                        tested += 1
    return tested


def check_C_boundary():
    # p | m: F = 1 + t^6 over F_3 is (1 + t^2)^3, singular at t^2 = -1 (a point of F_9)
    assert singular_point([[1]], 6, Fq(3, 2), ()) is not None, "p | m not detected"
    # index-2 lattice map t -> t^2 in characteristic 2 (m = 3 odd): F = (1 + t^3)^2
    assert singular_point([[2]], 3, Fq(2, 1), ()) is not None, "index-p lattice map not detected"
    # index-2 sublattice in dimension 2, char 2: non-transverse on the face t_2 = 0
    C = [[2, 0], [0, 1]]
    assert minors_gcd(C) == 2
    assert singular_point(C, 3, Fq(2, 1), (1,)) is not None, "non-transversality on a stratum not detected"
    # the same charts in a characteristic not dividing m or the index: no singular point
    assert singular_point([[1]], 6, Fq(5, 2), ()) is None
    assert singular_point(C, 3, Fq(5, 1), (1,)) is None
    return 5


# ---------- D. integer right inverse ----------
def right_inverse(Ct):
    """Integer R with Ct R = I for a surjective integer matrix Ct (rows <= cols), by column operations."""
    r, c = len(Ct), len(Ct[0])
    A = [row[:] for row in Ct]
    U = [[int(i == j) for j in range(c)] for i in range(c)]  # A_current = Ct U

    def colop(j, k, q):  # col_j -= q col_k
        for row in A:
            row[j] -= q * row[k]
        for row in U:
            row[j] -= q * row[k]

    def swap(j, k):
        for row in A:
            row[j], row[k] = row[k], row[j]
        for row in U:
            row[j], row[k] = row[k], row[j]

    for i in range(r):
        while any(A[i][j] for j in range(i + 1, c)):
            j0 = min((j for j in range(i, c) if A[i][j]), key=lambda j: abs(A[i][j]))
            swap(i, j0)
            for j in range(i + 1, c):
                colop(j, i, A[i][j] // A[i][i])
        assert A[i][i] in (1, -1), "not surjective"
        if A[i][i] == -1:
            for row in A:
                row[i] = -row[i]
            for row in U:
                row[i] = -row[i]
    # A = [L | 0] with L lower unitriangular; solve L X = I, R = U[:, :r] X
    X = [[0] * r for _ in range(r)]
    for col in range(r):
        for i in range(r):
            X[i][col] = int(i == col) - sum(A[i][k] * X[k][col] for k in range(i))
    R = [[sum(U[i][k] * X[k][j] for k in range(r)) for j in range(r)] for i in range(c)]
    for i in range(r):
        for j in range(r):
            assert sum(Ct[i][k] * R[k][j] for k in range(c)) == int(i == j)
    return R


def check_D(n):
    for _ in range(n):
        d = random.randint(1, 4)
        a = random.randint(d, 5)
        C = random_chart(d, a, top=4)
        i0 = random.randint(0, d)
        rows = C[:i0] + [[0] * a] + C[i0:]          # d+1 rows, row i0 zero
        Ct = [[1] + row for row in rows]            # augmented exponent matrix [1 | C]
        right_inverse(Ct)
    return n


# ---------- E. Lean scan ----------
def check_E():
    return scan_lean(open(os.path.join(HERE, "..", "lean", "ToricFermatBridge.lean"), encoding="utf-8").read())


def scan_lean(src):
    code = "\n".join(l.split("--")[0] for l in src.splitlines())
    for bad in ("sorry", "admit", "native_decide"):
        assert bad not in code, bad
    assert not any(l.strip().startswith("axiom ") for l in code.splitlines())
    return 1


# ---------- F. mutations ----------
def must_fail(f, *args):
    try:
        f(*args)
    except AssertionError:
        return 1
    raise AssertionError(f"mutation not rejected: {f.__name__}")


def main():
    nA = check_A(CASES)
    print(f"A: Smith normal form invariants agree with the paper for {nA} Delsarte matrices; triple cover m(Y) = 33")
    nB = check_B(CASES)
    print(f"B: Proposition 4.1 identities hold by integer exponent arithmetic for {nB} matrices")
    trials = [(1, 1, 2, [2, 3, 5, 7]), (1, 2, 1, [2, 3, 5, 7, 11, 13, 17, 19]), (2, 2, 1, [2, 3, 5, 7, 11, 13, 17, 19]),
              (1, 2, 2, [2, 3, 5, 7]), (2, 2, 2, [2, 3, 5, 7]), (2, 3, 1, [2, 3, 5, 7]), (3, 3, 1, [2, 3, 5])]
    nC = check_C(trials)
    nCb = check_C_boundary()
    print(f"C: {nC} (chart, face, field) cases with no singular point; {nCb} boundary cases behave as stated")
    nD = check_D(200)
    print(f"D: integer right inverse constructed and checked for {nD} random augmented exponent matrices")
    check_E()
    print("E: Lean source contains no sorry, admit, native_decide or axiom")
    k = 0
    bad = dict(CASES)
    A0 = CASES["Klein cubic surface"]
    bad["Klein cubic surface"] = (A0[0], A0[1], A0[2], 15)            # wrong m(X)
    k += must_fail(check_A, bad)
    k += must_fail(check_B, {"x": (A0[0], 15, 5, 5)})                 # wrong m_A
    k += must_fail(chart_smooth, [[1]], 6, 3, 2, ())                   # p divides m
    k += must_fail(chart_smooth, [[2, 0], [0, 1]], 3, 2, 1, (1,))      # index-2 lattice map, char 2
    k += must_fail(right_inverse, [[1, 0, 2], [1, 0, 4]])              # index-2 map: no integer right inverse
    k += must_fail(scan_lean, "theorem t : True := by sorry")          # Lean source with sorry
    print(f"F: {k} mutations rejected")
    print("stress: all checks passed")


if __name__ == "__main__":
    main()
