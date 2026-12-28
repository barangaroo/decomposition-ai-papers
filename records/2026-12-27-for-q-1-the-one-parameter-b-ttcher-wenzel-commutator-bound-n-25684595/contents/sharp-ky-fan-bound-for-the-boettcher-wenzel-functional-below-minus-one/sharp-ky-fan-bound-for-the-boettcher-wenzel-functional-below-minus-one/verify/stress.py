"""Stress tests: try to break the theorem and the certificate check.

1. Independent check of the first inequality of the theorem, for every partner B, at 30 fixed pairs
   (A, t), in exact arithmetic. For fixed A the functional f(A, B) is a Hermitian form in B, so the
   bound for every B is the statement that the n^2 x n^2 deficit matrix C(q) S(A) I - K_A is positive
   semidefinite. We build A = U diag(s) V* with rational unitary U, V (Cayley transforms) and rational
   singular values s, so S(A) is rational; t is rational, so q and C(q) are rational. The deficit has
   entries in Q(i); its real form over Q is tested by exact elimination.
   This route shares no code with the determinant expansions or the certificate.
2. Boundary cases: the parametrization identities, the equality pair in sizes 2 to 5, an equality
   case of rank two, and the diagonal example on which the Frobenius-norm proof does not extend.
3. Mutations: each must be rejected (theorem-level, discovery slice, both expansions, certificate,
   C++ builds without assertions).
4. python -O refusal of every Python program here.

Needs python-flint (for the two expansions), a C++20 compiler and GMP. Runs in verify/.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as Fr
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PY = sys.executable


# ---------- exact complex rationals ----------
class Q:
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = Fr(re), Fr(im)

    def __add__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return Q(-self.re, -self.im)

    def __mul__(self, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return Q(self.re, -self.im)

    def inv(self):
        d = self.re * self.re + self.im * self.im
        assert d != 0
        return Q(self.re / d, -self.im / d)

    def iszero(self):
        return self.re == 0 and self.im == 0


def zeros(n, m=None):
    return [[Q() for _ in range(m if m is not None else n)] for _ in range(n)]


def eye(n):
    M = zeros(n)
    for i in range(n):
        M[i][i] = Q(1)
    return M


def mul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Q()) for j in range(len(B[0]))]
            for i in range(len(A))]


def adj(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def inverse(A):
    n = len(A)
    M = [row[:] + e for row, e in zip(A, eye(n))]
    for j in range(n):
        p = next(i for i in range(j, n) if not M[i][j].iszero())
        M[j], M[p] = M[p], M[j]
        s = M[j][j].inv()
        M[j] = [x * s for x in M[j]]
        for i in range(n):
            if i != j and not M[i][j].iszero():
                f = M[i][j]
                M[i] = [x - f * y for x, y in zip(M[i], M[j])]
    return [row[n:] for row in M]


def cayley(X):
    """(I - X)(I + X)^{-1} is unitary when X is skew-Hermitian."""
    n = len(X)
    I = eye(n)
    U = mul([[I[i][j] - X[i][j] for j in range(n)] for i in range(n)],
            inverse([[I[i][j] + X[i][j] for j in range(n)] for i in range(n)]))
    UU = mul(adj(U), U)
    assert all((UU[i][j] - I[i][j]).iszero() for i in range(n) for j in range(n))
    return U


def skew(n, rng, scale):
    X = zeros(n)
    for i in range(n):
        X[i][i] = Q(0, Fr(rng.randint(-9, 9), scale))
        for j in range(i + 1, n):
            z = Q(Fr(rng.randint(-9, 9), scale), Fr(rng.randint(-9, 9), scale))
            X[i][j] = z
            X[j][i] = -z.conj()
    return X


# ---------- the functional and its deficit matrix ----------
def params(t):
    t = Fr(t)
    w, d = 1 + 2 * t - t * t, 1 - 2 * t - t * t
    q = -w / d
    C = (1 - t) ** 2 / d
    return q, C


def f_value(A, B, q):
    BA, AB = mul(B, A), mul(A, B)
    n = len(A)
    nBA = sum((x.re * x.re + x.im * x.im for r in BA for x in r), Fr(0))
    nAB = sum((x.re * x.re + x.im * x.im for r in AB for x in r), Fr(0))
    ip = sum(((BA[i][j].conj() * AB[i][j]).re for i in range(n) for j in range(n)), Fr(0))
    return nBA + q * nAB - (1 + q) * ip


def kernel_matrix(A, q):
    """Hermitian K with f(A, B) = vec(B)* K vec(B), basis E_ij -> index i*n+j."""
    n = len(A)
    N = n * n
    L1, L2 = zeros(N), zeros(N)  # B -> BA and B -> AB
    for i in range(n):
        for j in range(n):
            col = i * n + j
            for k in range(n):
                # (E_ij A)_{i,k} = A[j][k];  (A E_ij)_{k,j} = A[k][i]
                L1[i * n + k][col] = L1[i * n + k][col] + A[j][k]
                L2[k * n + j][col] = L2[k * n + j][col] + A[k][i]
    G11, G22 = mul(adj(L1), L1), mul(adj(L2), L2)
    G12, G21 = mul(adj(L1), L2), mul(adj(L2), L1)
    h = (1 + q) / 2
    return [[G11[a][b] + q * G22[a][b] - h * (G12[a][b] + G21[a][b]) for b in range(N)]
            for a in range(N)]


def psd(H):
    """Exact semidefiniteness test of a Hermitian matrix via its real symmetric form.
    Returns (is_psd, number of zero pivots)."""
    N = len(H)
    M = [[None] * (2 * N) for _ in range(2 * N)]
    for a in range(N):
        for b in range(N):
            x = H[a][b]
            M[a][b], M[a][b + N] = x.re, -x.im
            M[a + N][b], M[a + N][b + N] = x.im, x.re
    zero = 0
    n = 2 * N
    for j in range(n):
        p = M[j][j]
        if p < 0:
            return False, zero
        if p == 0:
            if any(M[j][k] != 0 for k in range(j + 1, n)):
                return False, zero
            zero += 1
            continue
        for i in range(j + 1, n):
            if M[i][j] != 0:
                f = M[i][j] / p
                M[i] = M[i][:j + 1] + [x - f * y for x, y in zip(M[i][j + 1:], M[j][j + 1:])]
    return True, zero


def deficit(A, svals, t, coef_shift=Fr(0), weight=None):
    q, C = params(t)
    s = sorted((Fr(x) for x in svals), reverse=True)
    S = s[0] ** 2 + s[1] ** 2 if weight is None else weight(s)
    K = kernel_matrix(A, q)
    N = len(K)
    return [[(Q((C - coef_shift) * S) if a == b else Q()) - K[a][b] for b in range(N)] for a in range(N)]


def build(n, sv, rng, scale, near_e12=False):
    U = cayley(skew(n, rng, scale))
    V = cayley(skew(n, rng, scale))
    if near_e12:  # leading right vector nearly orthogonal to the leading left vector
        P = zeros(n)
        P[0][1] = P[1][0] = Q(1)
        for i in range(2, n):
            P[i][i] = Q(1)
        V = mul(U, mul(P, V))
    D = zeros(n)
    for i, x in enumerate(sv):
        D[i][i] = Q(x)
    return mul(U, mul(D, adj(V)))


def theorem_checks():
    rng = random.Random(20261227)
    ts = [Fr(1, 10), Fr(1, 4), Fr(2, 5), Fr(12, 29)]
    count = 0
    cases = []
    for n in (3, 4):
        for k in range(12):
            s2 = Fr(rng.randint(1, 40), 100)
            sv = [Fr(1), s2] + sorted((s2 * Fr(rng.randint(0, 10), 10) for _ in range(n - 2)), reverse=True)
            cases.append((n, sv, k % 2 == 1, 10 + 10 * (k % 3)))
    cases.append((5, [Fr(1), Fr(1, 5), Fr(1, 6), Fr(1, 7), Fr(1, 8)], True, 20))
    cases.append((5, [Fr(1), Fr(1, 3), Fr(1, 3), Fr(1, 3), Fr(0)], False, 10))
    seen = set()
    for n, sv, near, scale in cases:
        A = build(n, sv, rng, scale, near)
        seen.add(tuple((x.re, x.im) for row in A for x in row))
        t = ts[count % len(ts)]
        ok, _ = psd(deficit(A, sv, t))
        assert ok, (n, sv, t)
        count += 1
    # Example from the remarks on the Frobenius-norm proof: A = diag(2,1,1), every t above.
    D = zeros(3)
    for i, x in enumerate((2, 1, 1)):
        D[i][i] = Q(x)
    seen.add(tuple((x.re, x.im) for row in D for x in row))
    assert len(seen) == len(cases) + 1  # every tested matrix is different
    for t in ts:
        ok, _ = psd(deficit(D, (2, 1, 1), t))
        assert ok
        count += 1
    return count, len(seen)


def boundary_checks():
    n_checks = 0
    for t in (Fr(1, 1000), Fr(1, 10), Fr(1, 4), Fr(2, 5), Fr(12, 29), Fr(4141, 10000)):
        assert 0 < t and t * t + 2 * t < 1  # 0 < t < sqrt(2) - 1
        w, d = 1 + 2 * t - t * t, 1 - 2 * t - t * t
        q, C = params(t)
        rho, K = 2 * t / w, (1 - t) ** 2 / w
        assert q < -1
        assert (2 * C - 1 - q) ** 2 == 2 * (1 + q * q) and 2 * C - 1 - q > 0  # C = C_q
        assert (1 - rho) ** 2 == K * (1 + 2 * t * t / w) and 1 / abs(q) == 1 - 2 * rho
        # equality pair A = E12, B = E11 + t E22 in sizes 2..5
        for n in range(2, 6):
            A, B = zeros(n), zeros(n)
            A[0][1] = Q(1)
            B[0][0], B[1][1] = Q(1), Q(t)
            assert f_value(A, B, q) == C * 1 * (1 + t * t)
            n_checks += 1
    # q decreases from -1 to -infinity as t runs over (0, sqrt(2)-1)
    qs = [params(Fr(k, 1000))[0] for k in range(1, 415)]
    assert all(a > b for a, b in zip(qs, qs[1:])) and qs[0] > Fr(-11, 10) and qs[-1] < -1000
    return n_checks


def theorem_mutations():
    rejected = 0
    t = Fr(1, 4)
    # (a) the equality pair: the deficit is singular, and lowering the constant by 1/1000 breaks it
    A = zeros(3)
    A[0][1] = Q(1)
    ok, z = psd(deficit(A, (1, 0, 0), t))
    assert ok and z > 0
    ok, _ = psd(deficit(A, (1, 0, 0), t, coef_shift=Fr(1, 1000)))
    assert not ok
    rejected += 1
    # (b) A = diag(1, t, 0) has an equality partner; replacing s1^2 + s2^2 by s1^2 breaks the bound
    D = zeros(3)
    D[0][0], D[1][1] = Q(1), Q(t)
    ok, z = psd(deficit(D, (1, t, 0), t))
    assert ok and z > 0
    ok, _ = psd(deficit(D, (1, t, 0), t, weight=lambda s: s[0] ** 2))
    assert not ok
    rejected += 1
    return rejected


# ---------- programs ----------
def cxx():
    c = [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-ftrapv"]
    for d in ("/opt/homebrew", "/usr/local"):
        if Path(d, "include", "gmpxx.h").exists():
            return c + ["-isystem", f"{d}/include", f"-L{d}/lib"]
    return c


def run(args, ok=True, need=None):
    r = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, cwd=HERE)
    if ok:
        assert r.returncode == 0, r.stdout[-400:]
    else:
        assert r.returncode != 0, ("mutation accepted", args)
        if need:
            assert need in r.stdout, (need, r.stdout[-400:])
    return r.stdout


def program_checks(w):
    out = {}
    # discovery slice: base case, main test, and the raised lower bound must fail
    out["slice"] = run([PY, "-I", "-B", "micro_test.py"]).strip().splitlines()[-1]
    run([PY, "-I", "-B", "micro_test.py", "--base"])
    rejected = 0
    run([PY, "-I", "-B", "micro_test.py", "--mutate"], ok=False, need="AssertionError")
    rejected += 1
    # damaged determinants in both expansions
    for f in ("polynomial.py", "independent.py"):
        run([PY, "-I", "-B", f, "--mutate"], ok=False, need="AssertionError")
        rejected += 1
    # C++ builds with assertions disabled must not compile
    for f in ("positive.cpp", "witness_check.cpp"):
        run(cxx() + ["-DNDEBUG", "-fsyntax-only", f], ok=False, need="error:")
        rejected += 1
    # damaged certificates: each must be rejected by the standalone checker
    run([PY, "-I", "-B", "independent.py", str(w / "two")])
    run(cxx() + ["witness_check.cpp", "-lgmpxx", "-lgmp", "-o", str(w / "check")])
    lines = (HERE / "certificate.txt").read_text().splitlines(keepends=True)
    m = next(i for i, l in enumerate(lines) if l.startswith("M "))
    it = next(i for i, l in enumerate(lines) if l.startswith("I "))

    def field(line, k, fn):
        p = line.split()
        p[k] = fn(p[k])
        return " ".join(p) + "\n"

    damaged = {
        "zero allocation": lines[:m + 1] + [field(lines[m + 1], 6, lambda x: "0")] + lines[m + 2:],
        "scalar group times 1000": lines[:m + 1] + [field(lines[m + 1], 8, lambda x: str(int(x) * 1000))] + lines[m + 2:],
        "missing first root": lines[2:],
        "duplicated interval triple": lines[:it] + [f"I {int(lines[it].split()[1]) + 1}\n", lines[it + 1]] + lines[it + 1:],
        "wrong patch order": [lines[0].replace(" A", " D")] + lines[1:],
    }
    for name, text in damaged.items():
        p = w / "bad.txt"
        p.write_text("".join(text))
        run([str(w / "check"), str(w / "two"), str(p)], ok=False, need="Assertion")
        rejected += 1
    # -O refusal
    refused = 0
    for f in sorted(HERE.glob("*.py")):
        r = subprocess.run([PY, "-O", "-I", "-B", str(f)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, cwd=HERE)
        assert r.returncode != 0 and "Verification requires assertions" in r.stdout, f.name
        refused += 1
    return out, rejected, refused


def main():
    n_thm, n_mat = theorem_checks()
    n_bd = boundary_checks()
    rej = theorem_mutations()
    with tempfile.TemporaryDirectory() as d:
        out, rej2, refused = program_checks(Path(d))
    print("slice test:", out["slice"])
    print(f"STRESS OK: bound confirmed exactly for every partner in {n_thm} cases ({n_mat} explicit matrices), "
          f"equality pair exact in {n_bd} cases, {rej + rej2} mutations rejected, {refused} -O refusals")


if __name__ == "__main__":
    main()
