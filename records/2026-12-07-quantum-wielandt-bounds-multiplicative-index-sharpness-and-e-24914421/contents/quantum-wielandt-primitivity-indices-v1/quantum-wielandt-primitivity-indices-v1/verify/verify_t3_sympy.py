#!/usr/bin/env python3
"""
Unified exact symbolic & rational verifier for Theorems 1-6 (release/paper.md).

Uses SymPy symbolic algebra, DomainMatrix, fractions.Fraction, and exact Q(sqrt(2)) arithmetic.
ZERO floating-point approximations and ZERO modular primes in any theorem assertion.
Every printed confirmation follows a failing assertion, plus 10 computation-level mutation tests.
"""
from fractions import Fraction
import heapq
import itertools
import math
import sympy as sp
from sympy.polys.matrices import DomainMatrix


class QSqrt2:
    """Exact field element a + b*sqrt(2) with a, b in Q."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self, other):
        if isinstance(other, QSqrt2):
            return self.a == other.a and self.b == other.b
        return self.a == Fraction(other) and self.b == 0

    def __neg__(self):
        return QSqrt2(-self.a, -self.b)

    def __add__(self, other):
        other = other if isinstance(other, QSqrt2) else QSqrt2(other)
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        other = other if isinstance(other, QSqrt2) else QSqrt2(other)
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        other = other if isinstance(other, QSqrt2) else QSqrt2(other)
        return QSqrt2(self.a * other.a + 2 * self.b * other.b,
                      self.a * other.b + self.b * other.a)

    def inv(self):
        denom = self.a * self.a - 2 * self.b * self.b
        assert denom != 0, "Division by zero in Q(sqrt(2))"
        return QSqrt2(self.a / denom, -self.b / denom)


def fast_poly_det(M):
    dm = DomainMatrix.from_Matrix(M).to_field()
    return sp.factor(dm.det().as_expr())


def vec_mat(A):
    D = A.rows
    return [sp.expand(A[i, j]) for i in range(D) for j in range(D)]


def exact_span_dims_sympy(Ks, max_k=10):
    D = Ks[0].rows
    D2 = D * D
    cur = list(Ks)
    dims = []
    basis = []
    for k in range(1, max_k + 1):
        M = sp.Matrix([vec_mat(X) for X in cur])
        dm = DomainMatrix.from_Matrix(M).to_field()
        _, pivs = dm.transpose().rref()
        r = len(pivs)
        dims.append(r)
        basis = [cur[i] for i in pivs]
        if r == D2:
            return dims, k, basis
        if k < max_k:
            cur = [sp.expand(X * K) for X in basis for K in Ks]
    return dims, None, basis


def span_dim_exact_Q(D, mats, L):
    def rref_mats(ms):
        piv = {}
        out = []
        for M in ms:
            v = [M[i][j] for i in range(D) for j in range(D)]
            for col, prow in piv.items():
                if v[col]:
                    f = v[col]
                    v = [v[t] - f * prow[t] for t in range(D * D)]
            lead = next((t for t in range(D * D) if v[t] != 0), -1)
            if lead != -1:
                inv = Fraction(1, 1) / v[lead]
                piv[lead] = [x * inv for x in v]
                out.append(M)
                if len(out) == D * D:
                    break
        return out

    def mmul(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(D)) for j in range(D)] for i in range(D)]

    cur = rref_mats(mats)
    for _ in range(1, L):
        cur = rref_mats([mmul(K, M) for M in cur for K in mats])
    return len(cur)


def frobenius_num(A):
    A = sorted(set(A))
    a0 = A[0]
    if a0 == 1:
        return -1
    INF = 10**12
    dist = [INF] * a0
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        for x in A[1:]:
            v = (u + x) % a0
            nd = d + x
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    return max(dist) - a0


def verify_theorem_1():
    print("[1/6] Verifying Theorem 1 (Ekblad 2026 refutation, L244, D=2 hierarchy)...")
    A2 = sp.Matrix([[0, 0], [1, 0]])
    Bs2 = sp.Matrix([[0, 1], [0, 1]])
    phi2 = lambda X: A2.T * X * A2 + sp.Rational(1, 2) * Bs2.T * X * Bs2
    E2 = lambda X: A2 * X * A2.T + sp.Rational(1, 2) * Bs2 * X * Bs2.T

    assert phi2(sp.eye(2)) == sp.eye(2)
    assert A2.T * A2 + sp.Rational(1, 2) * Bs2.T * Bs2 == sp.eye(2)
    choi = sp.zeros(4, 4)
    Pmat = sp.zeros(4, 4)
    for i in range(2):
        for j in range(2):
            Eij = sp.zeros(2, 2); Eij[i, j] = 1
            blk = phi2(Eij)
            for r in range(2):
                for c in range(2):
                    choi[2 * i + r, 2 * j + c] = blk[r, c]
                    Pmat[2 * r + c, 2 * i + j] = blk[r, c]
    assert choi == choi.T and all(ev >= 0 for ev in choi.eigenvals().keys())
    assert Pmat.eigenvals() == {sp.Integer(1): 1, sp.Rational(-1, 2): 1, sp.Integer(0): 2}

    rho2 = sp.Matrix([[1, 1], [1, 2]]) / 3
    assert E2(rho2) == rho2 and rho2.det() == sp.Rational(1, 9) and rho2[0, 0] > 0

    p0 = sp.Matrix([[1, -1], [-1, 1]]) / 2
    q0 = sp.Matrix([[1, 0], [0, 0]])
    q1 = sp.Matrix([[0, 0], [0, 1]])
    assert phi2(p0) == q0 / 2
    assert phi2(phi2(p0)) == q1 / 4 and phi2(phi2(p0)).det() == 0
    assert phi2(phi2(phi2(p0))) == sp.diag(sp.Rational(1, 4), sp.Rational(1, 8))
    assert (rho2 * p0).trace() == sp.Rational(1, 6)
    assert (rho2 * q0).trace() == sp.Rational(1, 3)
    assert (rho2 * q1).trace() == sp.Rational(2, 3)

    Ks = [A2.T, Bs2.T]
    words3 = [K1 * K2 * K3 for K1 in Ks for K2 in Ks for K3 in Ks]
    assert sp.Matrix([vec_mat(w) for w in words3]).rank() == 4

    # Symbolic Schwarz-No-Pancake
    z0, z1 = sp.symbols("z0 z1", real=True)
    alpha2 = (1 - z1**2) / (1 - z0**2)
    beta = alpha2 * z0 / z1
    gamma = sp.simplify(z1 - beta * z0)
    assert sp.simplify(gamma / (1 - alpha2) - 1 / z1) == 0

    a_s, b_s, g_s, sgn = sp.symbols("a b g sgn", real=True)
    s0, s1 = sp.eye(2), sp.Matrix([[0, 1], [1, 0]])
    s2, s3 = sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.Matrix([[1, 0], [0, -1]])
    def phi0(X):
        return ((X.trace() / 2 + g_s * (X * s3).trace() / 2) * s0
                + a_s * ((X * s1).trace() / 2) * s1
                + sgn * a_s * ((X * s2).trace() / 2) * s2
                + b_s * ((X * s3).trace() / 2) * s3)
    for eps in [1, -1]:
        A_nil = s1 + eps * sp.I * s2
        diff = phi0(A_nil.H * A_nil) - phi0(A_nil).H * phi0(A_nil)
        assert sp.simplify(sp.expand(diff.trace()).subs(sgn**2, 1) / 2 - 2 * (1 - a_s**2 - eps * g_s)) == 0

    # Exact rational q_pos(2) = 4 positive map: ball-preservation SOS + both P cap C orbits
    Rz = sp.Matrix([[sp.Rational(-4, 5), sp.Rational(3, 5), 0],
                    [sp.Rational(-3, 5), sp.Rational(-4, 5), 0], [0, 0, 1]])
    E0 = sp.diag(sp.Rational(4, 5), sp.Rational(4, 5), 0)
    Rx = sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
    M, t = Rx * E0 * Rz, sp.Matrix([0, sp.Rational(-3, 5), 0])
    x1, x2, x3 = sp.symbols("x1 x2 x3", real=True)
    y_sym = sp.Matrix([x1, x2, x3])
    img_sym = M * y_sym + t
    assert sp.simplify((1 - (img_sym.T * img_sym)[0, 0])
                       - sp.Rational(16, 25) * (1 - x1**2 - x2**2)) == 0
    for pt, steps in [(sp.Matrix([sp.Rational(4, 5), sp.Rational(-3, 5), 0]), 3),
                      (sp.Matrix([sp.Rational(-4, 5), sp.Rational(-3, 5), 0]), 2)]:
        cur = pt
        ns = []
        for _ in range(4):
            ns.append((cur.T * cur)[0, 0])
            cur = M * cur + t
        assert all(ns[k] == 1 for k in range(steps)) and ns[steps] < 1
    y = sp.Matrix([sp.Rational(-4, 5), sp.Rational(3, 5), 0])
    ns = []
    for _ in range(5):
        ns.append((y.T * y)[0, 0])
        y = M * y + t
    assert ns[:4] == [1, 1, 1, 1] and ns[4] == sp.Rational(243169, 390625) < 1
    print("  OK Theorem 1.")


def verify_theorem_2():
    print("[2/6] Verifying Theorem 2 (All-D CPTP q(E_D) = D^2 - D + 1, D = 2..6 over Q)...")
    for D in [2, 3, 4, 5, 6]:
        A = sp.zeros(D, D)
        for j in range(D - 1):
            A[j + 1, j] = 1
        Bs = sp.zeros(D, D); Bs[0, D - 1] = 1; Bs[1, D - 1] = 1
        assert A.T * A + sp.Rational(1, 2) * Bs.T * Bs == sp.eye(D)
        T = sp.eye(D) + A
        rho = (T * T.T) / (2 * D - 1)
        assert A * rho * A.T + sp.Rational(1, 2) * Bs * rho * Bs.T == rho
        assert rho.det() == sp.Rational(1, (2 * D - 1) ** D) and rho.trace() == 1
        uD = sp.Matrix([(-1) ** j for j in range(D)])
        vD = sp.zeros(D, 1); vD[0, 0] = 1
        X = vD * vD.T
        L_crit = D * D - D
        for k in range(1, L_crit + 2):
            X = A * X * A.T + sp.Rational(1, 2) * Bs * X * Bs.T
            if k == L_crit:
                assert (uD.T * X * uD)[0, 0] == 0 and X.rank() == D - 1
            elif k == L_crit + 1:
                assert (uD.T * X * uD)[0, 0] > 0 and X.rank() == D
        Aq = [[Fraction(int(A[i, j])) for j in range(D)] for i in range(D)]
        Bsq = [[Fraction(int(Bs[i, j])) for j in range(D)] for i in range(D)]
        assert span_dim_exact_Q(D, [Aq, Bsq], L_crit) == D * D - 1
        assert span_dim_exact_Q(D, [Aq, Bsq], L_crit + 1) == D * D
        if D <= 5:
            Pmat = sp.zeros(D * D, D * D)
            for i in range(D):
                for j in range(D):
                    Eij = sp.zeros(D, D); Eij[i, j] = 1
                    out = A.T * Eij * A + sp.Rational(1, 2) * Bs.T * Eij * Bs
                    for r in range(D):
                        for c in range(D):
                            Pmat[r * D + c, i * D + j] = out[r, c]
            G = sp.zeros(D * D, D * D)
            for a in range(D * D):
                ia, ja = divmod(a, D)
                for b in range(D * D):
                    ib, jb = divmod(b, D)
                    if ia == ib:
                        G[a, b] = rho[jb, ja]
            Tperm = sp.zeros(D * D, D * D)
            for i in range(D):
                for j in range(D):
                    Tperm[j * D + i, i * D + j] = 1
            Pk = sp.eye(D * D)
            dims_M = []
            for k in range(1, D + 1):
                Pk = Pmat * Pk
                Dk = G - Pk.T * G * Pk
                dim_Mk = D * D - Dk.col_join(Tperm.T * Dk * Tperm).rank()
                dims_M.append(dim_Mk)
                assert dim_Mk == (D - 1 - k) ** 2 + 1
                if dim_Mk == 1:
                    break
            assert len(dims_M) == D - 1
    print("  OK Theorem 2 (D=2..6 exact Q, kappa(phi_D) = D-1 for D=2..5).")


def verify_theorem_3():
    print("[3/6] Verifying Theorem 3 (All-D kappa(Phi_D^{bistoch}) = 2D - 2, D = 2..6 over Q(sqrt(2)))...")
    inv_s2 = QSqrt2(0, Fraction(1, 2))
    for D in [2, 3, 4, 5, 6]:
        H = [[QSqrt2(1 if i == j else 0) for j in range(D)] for i in range(D)]
        H[0][0] = inv_s2; H[0][1] = inv_s2; H[1][0] = inv_s2; H[1][1] = -inv_s2
        U = [[H[(i - 1) % D][j] for j in range(D)] for i in range(D)]
        for i in range(D):
            for j in range(D):
                s = sum((U[i][k] * U[j][k] for k in range(D)), QSqrt2(0))
                assert s == QSqrt2(1 if i == j else 0)
        v = [QSqrt2(1 if i == D - 1 else 0) for i in range(D)]
        piv = {}
        dims_comm = []
        for _ in range(1, 2 * D - 1):
            Pv = [[v[i] * v[j] for j in range(D)] for i in range(D)]
            for a in range(D):
                for b in range(D):
                    row = [QSqrt2(0)] * (D * D)
                    for c in range(D):
                        row[a * D + c] = row[a * D + c] + Pv[c][b]
                        row[c * D + b] = row[c * D + b] - Pv[a][c]
                    for col, prow in piv.items():
                        if row[col]:
                            f = row[col]
                            row = [row[t] - f * prow[t] for t in range(D * D)]
                    lead = next((t for t in range(D * D) if row[t]), -1)
                    if lead != -1:
                        inv_l = row[lead].inv()
                        piv[lead] = [x * inv_l for x in row]
            dims_comm.append(D * D - len(piv))
            v = [sum((U[r][c] * v[r] for r in range(D)), QSqrt2(0)) for c in range(D)]
        expected = [(D - m) ** 2 + m for m in range(1, D)] + [2 * D - 1 - m for m in range(D, 2 * D - 1)]
        assert dims_comm == expected
    print("  OK Theorem 3 (D=2..6 exact Q(sqrt(2))).")


def verify_theorem_4():
    print("[4/6] Verifying Theorem 4 (Bistochastic strict growth, singular channels, Krylov Frobenius)...")
    c1, c2, c3 = sp.symbols("c1 c2 c3")
    E01 = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
    E02 = sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
    E12 = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, -1, 0]])
    so3_base = [E01, E02, E12]

    # 4A-B: Singular primitive bistochastic channels D = 3, 4, 5
    for D, exp_w in [(3, 2), (4, 5), (5, 7)]:
        SD = sp.zeros(D, D)
        for j in range(D):
            SD[(j + 1) % D, j] = 1
        Ks = []
        for B in so3_base:
            T = sp.zeros(D, D)
            T[:3, :3] = B / sp.sqrt(2)
            if D > 3:
                T[3:, 3:] = sp.eye(D - 3) / sp.sqrt(3)
            Ks.append(SD * T)
        assert sp.simplify(sum((K.H * K for K in Ks), sp.zeros(D, D))) == sp.eye(D)
        assert sp.simplify(sum((K * K.H for K in Ks), sp.zeros(D, D))) == sp.eye(D)
        assert sp.simplify((c1 * Ks[0] + c2 * Ks[1] + c3 * Ks[2]).det()) == 0
        Ks_scaled = [sp.simplify(sp.sqrt(6) * K) for K in Ks]
        dims, w, _ = exact_span_dims_sympy(Ks_scaled, max_k=9)
        assert w == exp_w and w <= D * D - 2
        assert all(dims[i] < dims[i + 1] for i in range(len(dims) - 1))

    # 4A imprimitive equality characterization at D = 6: S^5 = U S^4 = S^4 U
    S6 = sp.zeros(6, 6)
    for j in range(6):
        S6[(j + 1) % 6, j] = 1
    Ks6 = [S6 * sp.kronecker_product(sp.eye(2), B) for B in so3_base]
    assert sum((K.T * K for K in Ks6), sp.zeros(6, 6)) == 2 * sp.eye(6)
    assert sum((K * K.T for K in Ks6), sp.zeros(6, 6)) == 2 * sp.eye(6)
    assert sp.simplify((c1 * Ks6[0] + c2 * Ks6[1] + c3 * Ks6[2]).det()) == 0
    dims6, _, _ = exact_span_dims_sympy(Ks6, max_k=6)
    assert dims6 == [3, 9, 16, 18, 18, 18]
    _, _, b4 = exact_span_dims_sympy(Ks6, max_k=4)
    _, _, b5 = exact_span_dims_sympy(Ks6, max_k=5)
    M_b5 = sp.Matrix([vec_mat(X) for X in b5])
    assert DomainMatrix.from_Matrix(sp.Matrix.vstack(M_b5, sp.Matrix([vec_mat(S6 * X) for X in b4]))).to_field().rank() == 18
    assert DomainMatrix.from_Matrix(sp.Matrix.vstack(M_b5, sp.Matrix([vec_mat(X * S6) for X in b4]))).to_field().rank() == 18

    # 4C: D=2 (4x4) and D=3 (9x9) basis determinants, phased c_{D+m}, Brauer {c, D-1, D} D=3..40
    a, b, ac, bc, ph = sp.symbols("a b ac bc ph")
    Q0_2 = sp.Matrix([[1, 0], [0, 0]])
    Q1_2 = sp.Matrix([a, b]) * sp.Matrix([[ac, bc]])
    M_2 = sp.Matrix([vec_mat(X) for X in [sp.eye(2), Q0_2, Q1_2, Q1_2 * Q0_2]])
    assert sp.simplify(M_2.det() + a * ac * b * bc) == 0

    U3s = sp.Matrix([[0, a, bc], [1, 0, 0], [0, b, -ac]])
    U3sc = sp.Matrix([[0, ac, b], [1, 0, 0], [0, bc, -a]])
    ws, wsc = [sp.Matrix([1, 0, 0])], [sp.Matrix([1, 0, 0])]
    for _ in range(4):
        ws.append((U3s * ws[-1]).applyfunc(lambda e: sp.simplify(e.subs(a * ac, 1 - b * bc))))
        wsc.append((U3sc * wsc[-1]).applyfunc(lambda e: sp.simplify(e.subs(a * ac, 1 - b * bc))))
    Qs = [ws[k] * wsc[k].T for k in range(5)]
    B3 = [sp.eye(3), Qs[0], Qs[1], Qs[2], Qs[2] * Qs[0], Qs[3], Qs[3] * Qs[0], Qs[3] * Qs[1], Qs[4]]
    det3 = sp.factor(sp.simplify(sp.Matrix([vec_mat(X) for X in B3]).det().subs(a * ac, 1 - b * bc)))
    assert sp.simplify(det3 - (-a**3 * (1 - b * bc)**2 * (b * bc)**4)) == 0

    for D in [3, 4, 5, 6]:
        Ustar = sp.zeros(D, D)
        for j in range(D - 2):
            Ustar[j + 1, j] = 1
        Ustar[0, D - 2] = a; Ustar[D - 1, D - 2] = b
        Ustar[0, D - 1] = ph * bc; Ustar[D - 1, D - 1] = -ph * ac
        assert sp.simplify(Ustar.det().subs(a * ac, 1 - b * bc) - ((-1) ** (D - 1)) * ph) == 0
        w = sp.zeros(D, 1); w[0, 0] = 1
        for d in range(1, 2 * D - 2):
            w = Ustar * w
            cd = sp.simplify(w[0, 0])
            if d <= D - 2:
                assert cd == 0
            elif d == D - 1:
                assert cd == a
            else:
                m = d - D
                assert sp.simplify(cd - (ph ** (m + 1)) * ((-1) ** m) * (ac ** m) * b * bc) == 0

    for D in range(3, 41):
        bound = D * D - 4 * D + 2
        for c in range(1, D - 1):
            d2 = math.gcd(c, D - 1)
            if 2 <= d2 < c:
                r1, r2 = c // d2, d2
                brauer = (D - 1) * (r1 - 1) + D * (r2 - 1) - c
                assert frobenius_num([c, D - 1, D]) <= brauer <= (D * (D - 2)) // 2 - 2 < bound

    # 4D. Exact sharpness of bistochasticity: non-bistochastic primitive CPTP plateau (D=4) & drop (D=5)
    # D=4: 0->{1,2,3}, 1->{0,1}, 2->0, 3->0 (rank-1 Kraus operators E_{ij} scaled by 1/sqrt(outdeg(j))).
    # Scaling each Kraus operator preserves span(S^k) identically; CPTP verified via exact rational weights.
    def check_digraph_cptp(D_g, edges_g, exp_dims):
        outdeg = {j: sum(1 for _, c in edges_g if c == j) for j in range(D_g)}
        assert all(outdeg[j] >= 1 for j in range(D_g))
        # Exact CPTP: sum_{i,j} (1/outdeg[j]) E_{ji} E_{ij} = I_D; non-unital: sum (1/outdeg[j]) E_{ij} E_{ji} != I_D
        row_sums = [sum(Fraction(1, outdeg[j]) for i, j in edges_g if i == r) for r in range(D_g)]
        assert any(rs != Fraction(1) for rs in row_sums), "Channel is unexpectedly unital"
        Ks_g = []
        for i, j in edges_g:
            M = [[Fraction(1 if (r == i and c == j) else 0) for c in range(D_g)] for r in range(D_g)]
            Ks_g.append(M)
        dims = [span_dim_exact_Q(D_g, Ks_g, k) for k in range(1, len(exp_dims) + 1)]
        assert dims == exp_dims, f"D={D_g} dims mismatch: {dims} != {exp_dims}"

    check_digraph_cptp(4, [(1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (0, 2), (0, 3)], [7, 12, 12, 16])
    check_digraph_cptp(5, [(1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (0, 2), (0, 3), (0, 4)], [9, 19, 16, 25])
    print("  OK Theorem 4 (singular channels D=3..5, imprimitive D=6, basis dets, phased c_{D+m}, Brauer D=3..40, D=4 plateau & D=5 drop).")


def verify_theorem_5():
    print("[5/6] Verifying Theorem 5 (q_bistoch(3) = 5 & w(3) = 7 via Congruence Forms I-II and Lemma B4)...")
    # Part 1: M_3 bistochastic chains (kappa=4 SU(3), Types I, II, III)
    a, b, ac, bc = sp.symbols("a b ac bc")
    Ustar = sp.Matrix([[0, a, bc], [1, 0, 0], [0, b, -ac]])
    U = sp.Matrix([[0, 1, 0], [ac, 0, bc], [b, 0, -a]])
    assert sp.simplify(Ustar.det().subs(a * ac, 1 - b * bc)) == 1
    assert (U * Ustar).applyfunc(lambda e: sp.simplify(e.subs(a * ac, 1 - b * bc))) == sp.eye(3)
    w0, w1, u = sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])
    v3 = (U * U * w0).applyfunc(lambda e: sp.simplify(e.subs(a * ac, 1 - b * bc)))
    eta, eta_c = sp.Matrix([0, ac, b]), sp.Matrix([0, a, bc])
    assert (U * eta).applyfunc(lambda e: sp.simplify(e.subs(a * ac, 1 - b * bc))) == v3
    assert sp.simplify((eta_c.T * sp.Matrix([0, v3[1], v3[2]]))[0, 0]) == 0
    v2_u = (U * U * u).applyfunc(lambda e: sp.simplify(e.subs(a * ac, 1 - b * bc)))
    assert sp.simplify((eta_c.T * sp.Matrix([0, v2_u[1], v2_u[2]]))[0, 0]) == 0
    assert (w1.T * (Ustar * w1))[0, 0] == 0
    # Type I symbolic check
    u00, u01, u10, u11, u12, u21, u22 = sp.symbols("u00 u01 u10 u11 u12 u21 u22")
    u00c, u01c, u10c, u11c, u12c, u21c, u22c = sp.symbols("u00c u01c u10c u11c u12c u21c u22c")
    U_I = sp.Matrix([[u00, u01, 0], [u10, u11, u12], [0, u21, u22]])
    U_IH = sp.Matrix([[u00c, u10c, 0], [u01c, u11c, u21c], [0, u12c, u22c]])
    G_I = U_IH * U_I
    assert sp.simplify(G_I[0, 2] - u10c * u12) == 0
    assert sp.simplify(G_I[2, 2] - (u12c * u12 + u22c * u22)) == 0
    assert U_I.subs({u10: 0, u01: 0}) * w0 == u00 * w0
    # Type II symbolic check
    cs, ss, csc, ssc, c02, c02c = sp.symbols("cs ss csc ssc c02 c02c")
    M_min = sp.Matrix([[cs * csc, c02 * cs * ssc], [c02c * ss * csc, ss * ssc]])
    assert sp.simplify(M_min.det() - (cs * csc) * (ss * ssc) * (1 - c02 * c02c)) == 0
    P_supp = sp.eye(3) - sp.Matrix([cs, 0, ss]) * sp.Matrix([[csc, 0, ssc]])
    assert P_supp[0, 2] == -cs * ssc

    # Part 2: Lemma B1 (compression-free singular -> so_3)
    x, y, z = sp.symbols("x y z")
    b12, b21, b22, c11, c12, c21 = sp.symbols("b12 b21 b22 c11 c12 c21")
    A0 = sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
    B1 = sp.Matrix([[0, b12, 1], [b21, b22, 0], [0, 1, 0]])
    B2 = sp.Matrix([[c11, c12, 0], [c21, 0, 1], [-1, 0, 0]])
    sol_b1 = sp.solve(sp.Poly(sp.expand((x * A0 + y * B1 + z * B2).det()), x, y, z).coeffs(),
                      [b12, b21, b22, c11, c12, c21], dict=True)
    assert len(sol_b1) == 1
    P_b1 = sp.diag(1, 1, -1) * sp.Matrix([[1, 0, -c21], [0, 1, c11], [0, 0, 1]]) * sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
    assert P_b1.det() == -1
    for M_t in [A0, B1.subs(sol_b1[0]), B2.subs(sol_b1[0])]:
        T = sp.expand(P_b1 * M_t)
        assert T + T.T == sp.zeros(3, 3)

    # Lemma B2: det(so_3 * G * so_3) = 2 * det(G)^3
    E01 = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
    E02 = sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
    E12 = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, -1, 0]])
    so3_base = [E01, E02, E12]
    G_sym = sp.Matrix(3, 3, sp.symbols("g0:9"))
    M_so3 = sp.Matrix([vec_mat(Ka * G_sym * Kb) for Ka in so3_base for Kb in so3_base])
    assert sp.expand(M_so3.det() - 2 * G_sym.det() ** 3) == 0

    # Lemma B3 (Blocker #1 fix): True GL_2(C) Congruence Forms I & II -> 4 pure-monomial 9x9 dets!
    a1, a2, mu = sp.symbols("a1 a2 mu")
    A1_I = sp.Matrix([[a1, 0, 1], [1, 0, 0], [0, 0, 0]])
    A2_I = sp.Matrix([[a2, mu, 0], [0, 0, 0], [1, 0, 0]])
    A1_II = sp.Matrix([[a1, 0, 1], [1, 0, 0], [0, 0, 0]])
    A2_II = sp.Matrix([[a2, -1, 1], [0, 0, 0], [1, 0, 0]])

    def w_mat(A1, A2, w):
        X = sp.eye(3)
        for ch in w:
            X = sp.expand(X * (A1 if ch == "1" else A2))
        return X

    def m_det(A1, A2, ws):
        return fast_poly_det(sp.Matrix([vec_mat(w_mat(A1, A2, w)) for w in ws]))

    w1_c = ["1111", "1112", "1121", "1211", "1212", "1221", "2111", "2112", "2121"]
    w2_c = ["2222", "2221", "2212", "2122", "2121", "2112", "1222", "1221", "1212"]
    wa_c = ["1121", "1122", "1212", "1221", "1222", "2112", "2121", "2122", "2212"]
    assert m_det(A1_I, A2_I, w1_c) == a1 ** 12 * mu ** 6
    assert m_det(A1_I, A2_I, w2_c) == a2 ** 12 * mu ** 6
    assert m_det(A1_II, A2_II, w1_c) == a1 ** 12
    assert m_det(A1_II.subs(a1, 0), A2_II.subs(a1, 0), wa_c) == a2 ** 4

    # Lemma B4: Case I Subcase 2a-ii (c2=0 6x6 minors, c2=1 3x3 minors + S^5 7x7 minor -1/c3)
    t1, t2, c3s = sp.symbols("t1 t2 c3s")
    M_c = sp.Matrix([[0, 0, 1], [1, 0, -t2], [0, 1, t1]])
    def word_MN(M_, N_, w):
        X = sp.eye(3)
        for ch in w:
            X = sp.expand(X * (M_ if ch == "M" else N_))
        return X

    N_c0 = sp.Matrix([[0, 0, 1], [0, 0, 0], [0, 0, 0]])
    M4_c0 = sp.Matrix([vec_mat(word_MN(M_c, N_c0, w)) for w in ["MMMM", "MMMN", "MMNM", "MNMM", "NMMM", "NMMN"]])
    assert sp.factor(M4_c0[:, [0, 2, 3, 4, 7, 8]].det()) == t1**2 * t2**2
    assert sp.factor(M4_c0[:, [0, 2, 3, 6, 7, 8]].det()) == t1**2 * (t1**2 - t2)
    assert sp.factor(M4_c0[:, [1, 2, 3, 4, 5, 7]].det()) == t2**3 * (t1**2 - t2)

    N_c1 = sp.Matrix([[0, 1, c3s], [0, 0, 0], [0, 0, 0]])
    M4_c1 = sp.Matrix([vec_mat(word_MN(M_c, N_c1, w))
                       for w in ["MMMM", "MMMN", "MMNM", "MNMM", "MNMN", "NMMM", "NMMN", "NMNM"]])
    assert M4_c1[[7, 4, 2], [0, 4, 6]] == sp.eye(3)
    r7, r4, r2 = M4_c1.row(7), M4_c1.row(4), M4_c1.row(2)
    rem_rows = []
    for idx in [0, 1, 3, 5, 6]:
        rr = M4_c1.row(idx) - M4_c1[idx, 0] * r7 - M4_c1[idx, 4] * r4 - M4_c1[idx, 6] * r2
        assert rr[0] == 0 and rr[4] == 0 and rr[6] == 0
        rem_rows.append(sp.Matrix([sp.expand(rr[j]) for j in [1, 2, 3, 5, 7, 8]]).T)
    R_rem = sp.Matrix.vstack(*rem_rows)
    assert sp.factor(R_rem[[1, 2, 4], [0, 2, 4]].det()) == -c3s**2 * t1
    assert sp.factor(R_rem.subs(c3s, 0)[[0, 1, 2], [0, 2, 3]].det()) == -(t1 * t2 - 1)**2
    v0 = sp.Matrix([[0, 1, 0]])
    Ms0 = M_c.subs(t1, 1 / t2)
    assert sp.simplify(sp.Matrix.vstack(v0, v0 * Ms0, v0 * Ms0 * Ms0).det()) == 0
    assert sp.factor(R_rem.subs(t1, 0)[[0, 1, 2], [0, 1, 2]].det()) == -c3s * (c3s * t2 + 1)
    M_crit = M_c.subs({t1: 0, t2: -1 / c3s})
    w5_7 = ["MMMMM", "MMMMN", "MMMNM", "MMNMM", "MNMMM", "NMMMM", "NMMMN"]
    M5_7 = sp.Matrix([[sp.cancel(word_MN(M_crit, N_c1, w)[i, j]) for i in range(3) for j in range(3)] for w in w5_7])
    assert sp.factor(M5_7[:, [0, 1, 2, 3, 4, 6, 7]].det()) == -1 / c3s
    print("  OK Theorem 5 (M_3 chains, B1, B2, Congruence Forms I-II 4 monomials, B4 minors).")


def verify_theorem_6():
    print("[6/6] Verifying Theorem 6 (D = 4 C*-subalgebras & symbolic (c,s,phi) orbits)...")
    # 1. All 10 proper unital C*-subalgebras of M_4(C)
    subalgebras = [
        ("C*I_4", [(1, 4)], 0),
        ("C*I_3 + C", [(1, 3), (1, 1)], 1),
        ("C*I_2 + C*I_2", [(1, 2), (1, 2)], 1),
        ("C*I_2 + C + C", [(1, 2), (1, 1), (1, 1)], 2),
        ("M_2 x I_2", [(2, 2)], 2),
        ("M_2 + C*I_2", [(2, 1), (1, 2)], 3),
        ("C^4", [(1, 1)] * 4, 3),
        ("M_2 + C + C", [(2, 1), (1, 1), (1, 1)], 4),
        ("M_2 + M_2", [(2, 1), (2, 1)], 5),
        ("M_3 + C", [(3, 1), (1, 1)], 5),
    ]
    for _, blocks, lam_exp in subalgebras:
        assert sum(n * m for n, m in blocks) == 4
        assert 2 * sum(n for n, _ in blocks) - len(blocks) - 1 == lam_exp

    # 2. Symbolic (c, s, ph) verification of Case 5(a) (M_2 + M_2, kappa = 5):
    # U^* e0 = e1, U^* e1 = e2, U^* e2 = c e0 + s e3, U^* e3 = ph*(sc e0 - cc e3) (|c|^2+|s|^2=1, |ph|=1).
    c, s, cc, sc, ph, phc = sp.symbols("c s cc sc ph phc")
    norm_subs = {c * cc: 1 - s * sc, ph * phc: 1}
    def simp(M):
        return M.applyfunc(lambda e: sp.simplify(sp.expand(e).subs(norm_subs)))

    Uh_5a = sp.Matrix([[0, 0, c, ph * sc],
                       [1, 0, 0, 0],
                       [0, 1, 0, 0],
                       [0, 0, s, -ph * cc]])
    U_5a = sp.Matrix([[0, 1, 0, 0],
                      [0, 0, 1, 0],
                      [cc, 0, 0, sc],
                      [phc * s, 0, 0, -phc * c]])
    assert simp(U_5a * Uh_5a) == sp.eye(4)
    e0, e1, e2, e3 = [sp.eye(4)[:, j] for j in range(4)]
    Ue0 = U_5a * e0
    U2e0 = simp(U_5a * Ue0)
    Ue3 = U_5a * e3
    U2e3 = simp(U_5a * Ue3)
    # Check Ue0 in P2 = span(e2, e3), orthogonal to e0, e1, Ue3:
    assert Ue0[0] == 0 and Ue0[1] == 0
    Ue0_H = sp.Matrix([[0, 0, c, ph * sc]])
    assert simp(Ue0_H * e0)[0, 0] == 0 and simp(Ue0_H * e1)[0, 0] == 0 and simp(Ue0_H * Ue3)[0, 0] == 0
    # Check U2e0 = cc*e1 + phc*s*(sc*e2 - phc*c*e3) mixes P1 and P2 (both P1 and P2 parts nonzero whenever c,s != 0):
    assert U2e0[1] == cc and U2e0[2] == phc * s * sc
    # Check U2e3 mixes P1 and P2:
    assert U2e3[1] == sc and U2e3[2] == -phc * c * sc

    # 3. Symbolic (c, s, ph) verification of Option 6A (M_2 + C + C, kappa = 5):
    # U^* e3 = e2, U^* e2 = e0, U^* e0 = c e1 + s e3, U^* e1 = ph*(sc e1 - cc e3)
    Uh_6A = sp.Matrix([[0, 0, 1, 0],
                       [c, ph * sc, 0, 0],
                       [0, 0, 0, 1],
                       [s, -ph * cc, 0, 0]])
    U_6A = sp.Matrix([[0, cc, 0, sc],
                      [0, phc * s, 0, -phc * c],
                      [1, 0, 0, 0],
                      [0, 0, 1, 0]])
    assert simp(U_6A * Uh_6A) == sp.eye(4)
    Ue3_6A = U_6A * e3
    Ue1_6A = U_6A * e1
    v4_6A = simp(U_6A * Ue3_6A)
    U2e1_6A = simp(U_6A * Ue1_6A)
    # Ue3 in B0 = span(e0, e1), orthogonal to e2, e3, Ue1:
    assert Ue3_6A[2] == 0 and Ue3_6A[3] == 0
    Ue3_6A_H = sp.Matrix([[s, -ph * cc, 0, 0]])
    assert simp(Ue3_6A_H * Ue1_6A)[0, 0] == 0
    # Both v4 = U^2 e3 and U^2 e1 mix blocks B0 = {0,1} and B1 = {2}:
    assert sp.simplify(v4_6A[2] - sc) == 0 and sp.simplify(v4_6A[0] - (-phc * c * cc).subs(norm_subs)) == 0
    assert sp.simplify(U2e1_6A[2] - cc) == 0 and sp.simplify(U2e1_6A[0] - (phc * s * cc).subs(norm_subs)) == 0

    # 4. Symbolic (c, s, ph) verification of BOTH missed Option 6B(iii) U e3 = u1 branches (Blocker #2 fix):
    # Basis ordering (u0, u1, e2, e3) where A_1 = M_2(u0, u1) + C e2 + C e3, A_2 = C I_2(u0, e2) + C u1 + C e3:
    # Branch (a): U e3 = u1, U u1 = u0, U u0 = c e2 + s e3, U e2 = ph*(sc e2 - cc e3)
    U_6Ba = sp.Matrix([[0, 1, 0, 0],
                       [0, 0, 0, 1],
                       [c, 0, ph * sc, 0],
                       [s, 0, -ph * cc, 0]])
    U_6Ba_H = sp.Matrix([[0, 0, cc, sc],
                         [1, 0, 0, 0],
                         [0, 0, phc * s, -phc * c],
                         [0, 1, 0, 0]])
    assert simp(U_6Ba_H * U_6Ba) == sp.eye(4)
    # supp(Phi^4(|e3><e3|)) = U(span(e2, e3)) = span(u1, ph*(sc e2 - cc e3)); its projector P_6Ba has (2,3) entry != 0 => not in A_1!
    w_a = sp.Matrix([0, 0, ph * sc, -ph * cc])
    w_a_H = sp.Matrix([[0, 0, phc * s, -phc * c]])
    P_6Ba = e1 * e1.T + w_a * w_a_H
    assert sp.simplify(P_6Ba[2, 3].subs(norm_subs) + c * sc) == 0

    # Branch (b): U e3 = u1, U u1 = e2, U e2 = c u0 + s e3, U u0 = ph*(sc u0 - cc e3)
    U_6Bb = sp.Matrix([[ph * sc, 0, c, 0],
                       [0, 0, 0, 1],
                       [0, 1, 0, 0],
                       [-ph * cc, 0, s, 0]])
    U_6Bb_H = sp.Matrix([[phc * s, 0, 0, -phc * c],
                         [0, 0, 1, 0],
                         [cc, 0, 0, sc],
                         [0, 1, 0, 0]])
    assert simp(U_6Bb_H * U_6Bb) == sp.eye(4)
    # supp(Phi^4(|e3><e3|)) = U(span(u0, e3)) = span(ph*(sc u0 - cc e3), u1); its projector P_6Bb has (0,3) entry = -c*sc != 0 => not in A_1!
    w_b = sp.Matrix([ph * sc, 0, 0, -ph * cc])
    w_b_H = sp.Matrix([[phc * s, 0, 0, -phc * c]])
    P_6Bb = e1 * e1.T + w_b * w_b_H
    assert sp.simplify(P_6Bb[0, 3].subs(norm_subs) + c * sc) == 0

    # 5. Rank-2 Schur multiplier C_rk2 check: PSD, rank 2, AND live channel orbits on Option 6A & Option 6B(iii)
    C_rk2 = sp.Matrix([[1, -sp.Rational(1, 2), -sp.Rational(1, 2)],
                       [-sp.Rational(1, 2), 1, -sp.Rational(1, 2)],
                       [-sp.Rational(1, 2), -sp.Rational(1, 2), 1]])
    assert C_rk2.rank() == 2 and all(ev >= 0 for ev in C_rk2.eigenvals())
    # Block-Schur multiplier mask for A_1 = M_2(0,1) + C e_2 + C e_3 using C_rk2
    def psi_rk2(X):
        blk = [0, 0, 1, 2]
        return sp.Matrix(4, 4, lambda i, j: C_rk2[blk[i], blk[j]] * X[i, j])
    sub_num = {c: sp.Rational(3, 5), cc: sp.Rational(3, 5), s: sp.Rational(4, 5), sc: sp.Rational(4, 5), ph: 1, phc: 1}
    U6A_n, Uh6A_n = U_6A.subs(sub_num), Uh_6A.subs(sub_num)
    X_n = e0 * e0.T
    rks_6A_rk2 = []
    for _ in range(7):
        X_n = U6A_n * psi_rk2(X_n) * Uh6A_n
        rks_6A_rk2.append(X_n.rank())
    assert rks_6A_rk2 == [1, 1, 1, 1, 2, 3, 4], f"Option 6A rank-2 C ranks: {rks_6A_rk2}"
    for U_br, Uh_br in [(U_6Ba.subs(sub_num), U_6Ba_H.subs(sub_num)),
                        (U_6Bb.subs(sub_num), U_6Bb_H.subs(sub_num))]:
        X_n = e3 * e3.T
        rks_br = []
        for _ in range(5):
            X_n = U_br * psi_rk2(X_n) * Uh_br
            rks_br.append(X_n.rank())
        assert rks_br == [1, 1, 1, 2, 3], f"Option 6B(iii) rank-2 C ranks: {rks_br}"

    # 6. Exact Q(sqrt(2)) verification of q(Phi_4^{bistoch}) = i(Phi_4^{bistoch}) = w(Phi_4^{bistoch}) = 8
    inv_s2 = QSqrt2(0, Fraction(1, 2))
    H4 = [[QSqrt2(1 if i == j else 0) for j in range(4)] for i in range(4)]
    H4[0][0] = inv_s2; H4[0][1] = inv_s2; H4[1][0] = inv_s2; H4[1][1] = -inv_s2
    U4 = [[H4[(i - 1) % 4][j] for j in range(4)] for i in range(4)]
    U4T = [[U4[j][i] for j in range(4)] for i in range(4)]
    Q4 = [[QSqrt2(1 if i == j == 3 else 0) for j in range(4)] for i in range(4)]
    P4 = [[QSqrt2(1 if i == j and i < 3 else 0) for j in range(4)] for i in range(4)]
    def mm4(A, B):
        return [[sum((A[i][k] * B[k][j] for k in range(4)), QSqrt2(0)) for j in range(4)] for i in range(4)]
    def rank4_q2(M):
        R = [row[:] for row in M]
        rk = 0
        for col in range(4):
            piv = next((r for r in range(rk, 4) if R[r][col]), -1)
            if piv == -1:
                continue
            R[rk], R[piv] = R[piv], R[rk]
            invp = R[rk][col].inv()
            R[rk] = [x * invp for x in R[rk]]
            for r in range(4):
                if r != rk and R[r][col]:
                    f = R[r][col]
                    R[r] = [R[r][t] - f * R[rk][t] for t in range(4)]
            rk += 1
        return rk
    half_q2 = QSqrt2(Fraction(1, 2), 0)
    X4 = [[QSqrt2(0)] * 4 for _ in range(4)]
    X4[0][0] = half_q2; X4[0][1] = -half_q2; X4[1][0] = -half_q2; X4[1][1] = half_q2
    rks_b4 = [rank4_q2(X4)]
    for _ in range(8):
        deph = [[P4[i][i] * X4[i][j] * P4[j][j] + Q4[i][i] * X4[i][j] * Q4[j][j] for j in range(4)] for i in range(4)]
        X4 = mm4(mm4(U4, deph), U4T)
        rks_b4.append(rank4_q2(X4))
    assert rks_b4 == [1, 1, 1, 1, 1, 1, 2, 3, 4], f"Phi_4^bistoch rank trajectory: {rks_b4}"
    K4_list = [mm4(U4, P4), mm4(U4, Q4)]
    cur_span = list(K4_list)
    dims_b4 = []
    for _ in range(8):
        piv = {}; basis_m = []
        for M_cur in cur_span:
            v = [M_cur[i][j] for i in range(4) for j in range(4)]
            for col, prow in piv.items():
                if v[col]:
                    f = v[col]
                    v = [v[t] - f * prow[t] for t in range(16)]
            lead = next((t for t in range(16) if v[t]), -1)
            if lead != -1:
                inv_l = v[lead].inv()
                piv[lead] = [x * inv_l for x in v]
                basis_m.append(M_cur)
                if len(basis_m) == 16:
                    break
        dims_b4.append(len(basis_m))
        cur_span = [mm4(X_b, K_b) for X_b in basis_m for K_b in K4_list]
    assert dims_b4 == [2, 3, 4, 6, 9, 13, 15, 16], f"Phi_4^bistoch span dims: {dims_b4}"

    # 7. Exhaustive classical D=4 doubly-stochastic (Birkhoff) maximum exponent = 5 (confirming Lewin 1974)
    bit_perms = []
    for p in itertools.permutations(range(4)):
        mask = 0
        for col, row in enumerate(p):
            mask |= 1 << (4 * row + col)
        bit_perms.append(mask)
    all_masks = set(bit_perms)
    frontier = set(bit_perms)
    while frontier:
        nxt = set()
        for m in frontier:
            for bp in bit_perms:
                nm = m | bp
                if nm not in all_masks:
                    nxt.add(nm)
        all_masks |= nxt
        frontier = nxt
    assert len(all_masks) == 7443
    def bmul4(a, b):
        out = 0
        for r in range(4):
            ra = (a >> (4 * r)) & 0xF
            for c in range(4):
                colb = (((b >> c) & 1) | (((b >> (4 + c)) & 1) << 1)
                        | (((b >> (8 + c)) & 1) << 2) | (((b >> (12 + c)) & 1) << 3))
                if ra & colb:
                    out |= 1 << (4 * r + c)
        return out
    prim_cnt, max_ds = 0, 0
    for m in all_masks:
        cur = m
        for k in range(1, 16):
            if cur == 0xFFFF:
                prim_cnt += 1
                if k > max_ds:
                    max_ds = k
                break
            cur = bmul4(cur, m)
    assert prim_cnt == 7229 and max_ds == 5
    print("  OK Theorem 6 (10 M_4 subalgebras, symbolic (c,s,phi) Case 5a/6A/6B(iii) + rank-2 C orbits, exact q(Phi_4^{bistoch})=w=8, Birkhoff D=4 max=5).")


def verify_mutations():
    print("[M] Running 10 computation-level mutation checks...")
    caught = 0
    # M1: Ekblad false bound q(phi_2) <= 2
    try:
        A2 = sp.Matrix([[0, 0], [1, 0]]); Bs2 = sp.Matrix([[0, 1], [0, 1]])
        p0 = sp.Matrix([[1, -1], [-1, 1]]) / 2
        f = lambda X: A2.T * X * A2 + sp.Rational(1, 2) * Bs2.T * X * Bs2
        assert f(f(p0)).det() > 0
    except AssertionError:
        caught += 1
    # M2: Theorem 2 false claim dim(S_3^6) == 9
    try:
        A3 = [[Fraction(1 if i == j + 1 else 0) for j in range(3)] for i in range(3)]
        Bs3 = [[Fraction(1 if i in (0, 1) and j == 2 else 0) for j in range(3)] for i in range(3)]
        assert span_dim_exact_Q(3, [A3, Bs3], 6) == 9
    except AssertionError:
        caught += 1
    # M3: Theorem 3 false claim kappa(Phi_3^{bistoch}) <= 3
    try:
        inv_s2 = QSqrt2(0, Fraction(1, 2))
        H = [[QSqrt2(1 if i == j else 0) for j in range(3)] for i in range(3)]
        H[0][0] = inv_s2; H[0][1] = inv_s2; H[1][0] = inv_s2; H[1][1] = -inv_s2
        U = [[H[(i - 1) % 3][j] for j in range(3)] for i in range(3)]
        v = [QSqrt2(1 if i == 2 else 0) for i in range(3)]
        piv = {}
        for _ in range(3):
            Pv = [[v[i] * v[j] for j in range(3)] for i in range(3)]
            for r in range(3):
                for c_i in range(3):
                    row = [QSqrt2(0)] * 9
                    for k in range(3):
                        row[r * 3 + k] = row[r * 3 + k] + Pv[k][c_i]
                        row[k * 3 + c_i] = row[k * 3 + c_i] - Pv[r][k]
                    for col, prow in piv.items():
                        if row[col]:
                            f = row[col]
                            row = [row[t] - f * prow[t] for t in range(9)]
                    lead = next((t for t in range(9) if row[t]), -1)
                    if lead != -1:
                        inv_l = row[lead].inv()
                        piv[lead] = [x * inv_l for x in row]
            v = [sum((U[r][c_i] * v[r] for r in range(3)), QSqrt2(0)) for c_i in range(3)]
        assert 9 - len(piv) == 1
    except AssertionError:
        caught += 1
    # M4: Theorem 4B perturbed singular span loses det == 0
    try:
        c1, c2, c3 = sp.symbols("c1 c2 c3")
        E01 = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
        E02 = sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
        E12 = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, -1, 0]])
        E_bad = E01.copy(); E_bad[2, 2] = 1
        assert sp.simplify((c1 * E_bad + c2 * E02 + c3 * E12).det()) == 0
    except AssertionError:
        caught += 1
    # M5: Theorem 4C {9, 10} at D=10 exceeds D^2 - 4D + 2 = 62
    try:
        assert frobenius_num([9, 10]) <= 10 * 10 - 4 * 10 + 2
    except AssertionError:
        caught += 1
    # M6: Theorem 5 Lemma B2 wrong coefficient 3 instead of 2
    try:
        E01 = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
        E02 = sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
        E12 = sp.Matrix([[0, 0, 0], [0, 0, 1], [0, -1, 0]])
        G_t = sp.Matrix([[1, 2, 0], [0, 1, 3], [1, 0, 1]])
        M_t = sp.Matrix([vec_mat(Ka * G_t * Kb) for Ka in [E01, E02, E12] for Kb in [E01, E02, E12]])
        assert M_t.det() == 3 * G_t.det() ** 3
    except AssertionError:
        caught += 1
    # M7: Theorem 5 Lemma B3 Congruence Form I fails if mu = 0 (singular B)
    try:
        a1, a2 = sp.symbols("a1 a2")
        A1_bad = sp.Matrix([[a1, 0, 1], [1, 0, 0], [0, 0, 0]])
        A2_bad = sp.Matrix([[a2, 0, 0], [0, 0, 0], [1, 0, 0]])
        w1_c = ["1111", "1112", "1121", "1211", "1212", "1221", "2111", "2112", "2121"]
        def wm(w):
            X = sp.eye(3)
            for ch in w:
                X = X * (A1_bad if ch == "1" else A2_bad)
            return X
        assert sp.Matrix([vec_mat(wm(w)) for w in w1_c]).det() != 0
    except AssertionError:
        caught += 1
    # M8: Theorem 6 Option 6B(iii) false claim that P_6Bb lies in A_1 = M_2 + C + C
    try:
        c_v, s_v = sp.Rational(3, 5), sp.Rational(4, 5)
        w_b = sp.Matrix([s_v, 0, 0, -c_v])
        P_b = sp.Matrix([0, 1, 0, 0]) * sp.Matrix([[0, 1, 0, 0]]) + w_b * w_b.T
        assert P_b[0, 3] == 0
    except AssertionError:
        caught += 1
    # M9: Theorem 4D false claim that every primitive CPTP channel has nondecreasing dim(S^k)
    try:
        edges5 = [(1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (0, 2), (0, 3), (0, 4)]
        Ks5 = [[[Fraction(1 if (r == i and c == j) else 0) for c in range(5)] for r in range(5)] for i, j in edges5]
        assert span_dim_exact_Q(5, Ks5, 3) >= span_dim_exact_Q(5, Ks5, 2)
    except AssertionError:
        caught += 1
    # M10: Theorem 6 false claim that Phi_4^{bistoch}^7(|-><-|_{01}) already has full rank 4
    try:
        inv_s2 = QSqrt2(0, Fraction(1, 2))
        H4 = [[QSqrt2(1 if i == j else 0) for j in range(4)] for i in range(4)]
        H4[0][0] = inv_s2; H4[0][1] = inv_s2; H4[1][0] = inv_s2; H4[1][1] = -inv_s2
        U4 = [[H4[(i - 1) % 4][j] for j in range(4)] for i in range(4)]
        U4T = [[U4[j][i] for j in range(4)] for i in range(4)]
        Q4 = [[QSqrt2(1 if i == j == 3 else 0) for j in range(4)] for i in range(4)]
        P4 = [[QSqrt2(1 if i == j and i < 3 else 0) for j in range(4)] for i in range(4)]
        def mm4_m(A, B):
            return [[sum((A[i][k] * B[k][j] for k in range(4)), QSqrt2(0)) for j in range(4)] for i in range(4)]
        half_q2 = QSqrt2(Fraction(1, 2), 0)
        X4 = [[QSqrt2(0)] * 4 for _ in range(4)]
        X4[0][0] = half_q2; X4[0][1] = -half_q2; X4[1][0] = -half_q2; X4[1][1] = half_q2
        for _ in range(7):
            deph = [[P4[i][i] * X4[i][j] * P4[j][j] + Q4[i][i] * X4[i][j] * Q4[j][j] for j in range(4)] for i in range(4)]
            X4 = mm4_m(mm4_m(U4, deph), U4T)
        R = [row[:] for row in X4]
        rk = 0
        for col in range(4):
            piv = next((r for r in range(rk, 4) if R[r][col]), -1)
            if piv != -1:
                R[rk], R[piv] = R[piv], R[rk]
                invp = R[rk][col].inv()
                R[rk] = [x * invp for x in R[rk]]
                for r in range(4):
                    if r != rk and R[r][col]:
                        f = R[r][col]
                        R[r] = [R[r][t] - f * R[rk][t] for t in range(4)]
                rk += 1
        assert rk == 4
    except AssertionError:
        caught += 1
    assert caught == 10, f"Expected 10 caught mutations, got {caught}"
    print(f"  OK Mutations: {caught}/10 falsified claims raised AssertionError.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    verify_theorem_5()
    verify_theorem_6()
    verify_mutations()
    print("\nVERIFICATION COMPLETE: Theorems 1-6 and 10/10 mutation checks succeeded (exit 0).")
