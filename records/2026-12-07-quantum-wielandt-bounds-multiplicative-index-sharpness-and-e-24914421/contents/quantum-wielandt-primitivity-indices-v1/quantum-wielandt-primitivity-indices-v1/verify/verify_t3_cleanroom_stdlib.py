#!/usr/bin/env python3
"""
Independent zero-dependency Python stdlib verifier for Theorems 1-6 (release/paper.md).

Uses ONLY Python standard library modules (`fractions`, `heapq`, `itertools`, `math`).
Zero SymPy, zero NumPy, zero SciPy, zero floating-point arithmetic, zero modular primes.
Includes exact field arithmetic over Q, Q(i), Q(sqrt(2)), and Q(sqrt(6)), plus 10 mutation tests.
"""
from fractions import Fraction
import heapq
import itertools
import math


def q_inv(x):
    return Fraction(1, 1) / x


class Qi:
    """Exact Gaussian rational a + b*i with a, b in Q."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __bool__(self): return bool(self.re or self.im)
    def __eq__(self, o):
        return (self.re == o.re and self.im == o.im) if isinstance(o, Qi) else (self.re == Fraction(o) and self.im == 0)
    def __neg__(self): return Qi(-self.re, -self.im)
    def conj(self): return Qi(self.re, -self.im)
    def norm2(self): return self.re * self.re + self.im * self.im
    def __add__(self, o):
        o = o if isinstance(o, Qi) else Qi(o)
        return Qi(self.re + o.re, self.im + o.im)
    def __sub__(self, o):
        o = o if isinstance(o, Qi) else Qi(o)
        return Qi(self.re - o.re, self.im - o.im)
    def __mul__(self, o):
        o = o if isinstance(o, Qi) else Qi(o)
        return Qi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    def inv(self):
        n2 = self.norm2()
        assert n2 != 0
        return Qi(self.re / n2, -self.im / n2)


class QQuad:
    """Exact element x + y*sqrt(d) in Q(sqrt(d)) with non-square d in Z."""
    __slots__ = ("x", "y", "d")

    def __init__(self, x=0, y=0, d=2):
        self.x = x if isinstance(x, Fraction) else Fraction(x)
        self.y = y if isinstance(y, Fraction) else Fraction(y)
        self.d = d

    def __bool__(self): return bool(self.x or self.y)
    def __eq__(self, o):
        if isinstance(o, QQuad):
            assert self.d == o.d
            return self.x == o.x and self.y == o.y
        return self.x == Fraction(o) and self.y == 0
    def __neg__(self): return QQuad(-self.x, -self.y, self.d)
    def __add__(self, o):
        o = o if isinstance(o, QQuad) else QQuad(o, 0, self.d)
        return QQuad(self.x + o.x, self.y + o.y, self.d)
    def __sub__(self, o):
        o = o if isinstance(o, QQuad) else QQuad(o, 0, self.d)
        return QQuad(self.x - o.x, self.y - o.y, self.d)
    def __mul__(self, o):
        o = o if isinstance(o, QQuad) else QQuad(o, 0, self.d)
        return QQuad(self.x * o.x + self.d * self.y * o.y, self.x * o.y + self.y * o.x, self.d)
    def inv(self):
        den = self.x * self.x - self.d * self.y * self.y
        assert den != 0
        return QQuad(self.x / den, -self.y / den, self.d)


def mat_zero(r, c, zero): return [[zero for _ in range(c)] for _ in range(r)]
def mat_eye(n, zero, one): return [[one if i == j else zero for j in range(n)] for i in range(n)]
def mat_add(A, B): return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]
def mat_sub(A, B): return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]
def mat_scale(s, A): return [[s * x for x in row] for row in A]
def mat_T(A): return [[A[r][c] for r in range(len(A))] for c in range(len(A[0]))]
def mat_H(A): return [[A[r][c].conj() for r in range(len(A))] for c in range(len(A[0]))]


def mat_mul(A, B, zero):
    m, k, n = len(A), len(B), len(B[0])
    out = mat_zero(m, n, zero)
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a:
                for j in range(n):
                    b = B[t][j]
                    if b:
                        out[i][j] = out[i][j] + a * b
    return out


def mat_trace(A, zero):
    s = zero
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def exact_rank(rows, zero, one, inv_fn):
    if not rows:
        return 0
    ncols = len(rows[0])
    piv = {}
    for raw in rows:
        v = list(raw)
        for col, prow in piv.items():
            f = v[col]
            if f:
                v = [v[j] - f * prow[j] for j in range(ncols)]
        lead = next((j for j in range(ncols) if v[j]), -1)
        if lead != -1:
            inv_l = inv_fn(v[lead])
            piv[lead] = [x * inv_l for x in v]
    return len(piv)


def exact_det(A, zero, one, inv_fn):
    n = len(A)
    M = [list(row) for row in A]
    det = one
    for col in range(n):
        pr = next((r for r in range(col, n) if M[r][col]), -1)
        if pr == -1:
            return zero
        if pr != col:
            M[col], M[pr] = M[pr], M[col]
            det = zero - det
        pv = M[col][col]
        det = det * pv
        inv_pv = inv_fn(pv)
        for r in range(col + 1, n):
            if M[r][col]:
                fac = M[r][col] * inv_pv
                for j in range(col, n):
                    M[r][j] = M[r][j] - fac * M[col][j]
    return det


def is_pos_def_Q(M):
    assert M == mat_T(M)
    for k in range(1, len(M) + 1):
        if exact_det([[M[i][j] for j in range(k)] for i in range(k)], Fraction(0), Fraction(1), q_inv) <= 0:
            return False
    return True


def is_pos_semidef_Q(M):
    assert M == mat_T(M)
    for k in range(1, len(M) + 1):
        for idxs in itertools.combinations(range(len(M)), k):
            if exact_det([[M[i][j] for j in idxs] for i in idxs], Fraction(0), Fraction(1), q_inv) < 0:
                return False
    return True


def span_dim_field(D, gens, L, zero, one, inv_fn):
    def red(ms):
        piv = {}
        out = []
        for M in ms:
            v = [M[i][j] for i in range(D) for j in range(D)]
            for col, prow in piv.items():
                f = v[col]
                if f:
                    v = [v[k] - f * prow[k] for k in range(D * D)]
            lead = next((k for k in range(D * D) if v[k]), -1)
            if lead != -1:
                inv_l = inv_fn(v[lead])
                piv[lead] = [x * inv_l for x in v]
                out.append(M)
                if len(out) == D * D:
                    break
        return out

    cur = red(gens)
    for _ in range(1, L):
        cur = red([mat_mul(G, M, zero) for M in cur for G in gens])
    return len(cur)


def frobenius_exact(gens):
    gens = sorted(set(gens))
    a0 = gens[0]
    if a0 == 1:
        return -1
    INF = 10**15
    dist = [INF] * a0
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u]:
            continue
        for g in gens[1:]:
            v = (u + g) % a0
            nd = d + g
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    return max(dist) - a0


def check_theorem_1():
    Z, O, half = Fraction(0), Fraction(1), Fraction(1, 2)
    A2, Bs2 = [[Z, Z], [O, Z]], [[Z, O], [Z, O]]
    phi2 = lambda X: mat_add(mat_mul(mat_mul(mat_T(A2), X, Z), A2, Z),
                             mat_scale(half, mat_mul(mat_mul(mat_T(Bs2), X, Z), Bs2, Z)))
    E2 = lambda X: mat_add(mat_mul(mat_mul(A2, X, Z), mat_T(A2), Z),
                           mat_scale(half, mat_mul(mat_mul(Bs2, X, Z), mat_T(Bs2), Z)))
    assert phi2(mat_eye(2, Z, O)) == mat_eye(2, Z, O)
    assert mat_add(mat_mul(mat_T(A2), A2, Z), mat_scale(half, mat_mul(mat_T(Bs2), Bs2, Z))) == mat_eye(2, Z, O)
    choi, P = mat_zero(4, 4, Z), mat_zero(4, 4, Z)
    for i in range(2):
        for j in range(2):
            Eij = mat_zero(2, 2, Z); Eij[i][j] = O
            blk = phi2(Eij)
            for r in range(2):
                for c in range(2):
                    choi[2 * i + r][2 * j + c] = blk[r][c]
                    P[2 * r + c][2 * i + j] = blk[r][c]
    assert is_pos_semidef_Q(choi)
    P2 = mat_mul(P, P, Z); P3 = mat_mul(P2, P, Z); P4 = mat_mul(P3, P, Z)
    assert mat_sub(mat_sub(P4, mat_scale(half, P3)), mat_scale(half, P2)) == mat_zero(4, 4, Z)
    rho2 = [[Fraction(1, 3), Fraction(1, 3)], [Fraction(1, 3), Fraction(2, 3)]]
    assert E2(rho2) == rho2 and mat_trace(rho2, Z) == O and is_pos_def_Q(rho2)
    p0 = [[half, -half], [-half, half]]
    q0, q1 = [[O, Z], [Z, Z]], [[Z, Z], [Z, O]]
    assert phi2(p0) == mat_scale(half, q0)
    assert phi2(phi2(p0)) == mat_scale(Fraction(1, 4), q1) and exact_det(phi2(phi2(p0)), Z, O, q_inv) == Z
    assert phi2(phi2(phi2(p0))) == [[Fraction(1, 4), Z], [Z, Fraction(1, 8)]]
    assert mat_trace(mat_mul(rho2, p0, Z), Z) == Fraction(1, 6)
    assert mat_trace(mat_mul(rho2, q0, Z), Z) == Fraction(1, 3)
    assert mat_trace(mat_mul(rho2, q1, Z), Z) == Fraction(2, 3)
    assert span_dim_field(2, [mat_T(A2), mat_T(Bs2)], 3, Z, O, q_inv) == 4

    for z0 in [Fraction(0), Fraction(1, 5), Fraction(1, 3)]:
        for z1 in [Fraction(1, 4), Fraction(2, 5), Fraction(4, 5)]:
            if z0 < z1:
                a2 = (1 - z1 * z1) / (1 - z0 * z0)
                gamma = z1 - (a2 * z0 / z1) * z0
                assert gamma == (1 - a2) / z1 and gamma > 1 - a2

    Rz = [[Fraction(-4, 5), Fraction(3, 5), Z], [Fraction(-3, 5), Fraction(-4, 5), Z], [Z, Z, O]]
    E0 = [[Fraction(4, 5), Z, Z], [Z, Fraction(4, 5), Z], [Z, Z, Z]]
    Rx = [[O, Z, Z], [Z, Z, -O], [Z, O, Z]]
    M = mat_mul(mat_mul(Rx, E0, Z), Rz, Z)
    t = [Z, Fraction(-3, 5), Z]
    assert mat_mul(mat_T(M), M, Z) == [[Fraction(16, 25), Z, Z], [Z, Fraction(16, 25), Z], [Z, Z, Z]]
    assert [sum(M[r][c] * t[r] for r in range(3)) for c in range(3)] == [Z, Z, Z]
    assert sum(x * x for x in t) == Fraction(9, 25)
    step = lambda v: [sum(M[r][c] * v[c] for c in range(3)) + t[r] for r in range(3)]
    n2 = lambda v: sum(x * x for x in v)
    y = [Fraction(-4, 5), Fraction(3, 5), Z]
    ns = [n2(y)]
    for _ in range(4):
        y = step(y); ns.append(n2(y))
    assert ns[:4] == [O, O, O, O] and ns[4] == Fraction(243169, 390625) < O
    print("  OK Clean-room Theorem 1.")


def check_theorem_2():
    Z, O, half = Fraction(0), Fraction(1), Fraction(1, 2)
    for D in [2, 3, 4, 5, 6]:
        A = [[O if i == j + 1 else Z for j in range(D)] for i in range(D)]
        Bs = [[O if (i in (0, 1) and j == D - 1) else Z for j in range(D)] for i in range(D)]
        assert mat_add(mat_mul(mat_T(A), A, Z), mat_scale(half, mat_mul(mat_T(Bs), Bs, Z))) == mat_eye(D, Z, O)
        T = mat_add(mat_eye(D, Z, O), A)
        rho = mat_scale(Fraction(1, 2 * D - 1), mat_mul(T, mat_T(T), Z))
        assert mat_add(mat_mul(mat_mul(A, rho, Z), mat_T(A), Z),
                       mat_scale(half, mat_mul(mat_mul(Bs, rho, Z), mat_T(Bs), Z))) == rho
        assert exact_det(rho, Z, O, q_inv) == Fraction(1, (2 * D - 1) ** D) and is_pos_def_Q(rho)
        u = [Fraction((-1) ** j) for j in range(D)]
        X = mat_zero(D, D, Z); X[0][0] = O
        L_crit = D * D - D
        for s in range(1, L_crit + 2):
            X = mat_add(mat_mul(mat_mul(A, X, Z), mat_T(A), Z),
                        mat_scale(half, mat_mul(mat_mul(Bs, X, Z), mat_T(Bs), Z)))
            if s == L_crit:
                assert sum(u[i] * X[i][j] * u[j] for i in range(D) for j in range(D)) == Z
                assert exact_rank(X, Z, O, q_inv) == D - 1
            elif s == L_crit + 1:
                assert sum(u[i] * X[i][j] * u[j] for i in range(D) for j in range(D)) > Z
                assert exact_rank(X, Z, O, q_inv) == D
        assert span_dim_field(D, [A, Bs], L_crit, Z, O, q_inv) == D * D - 1
        assert span_dim_field(D, [A, Bs], L_crit + 1, Z, O, q_inv) == D * D
    print("  OK Clean-room Theorem 2 (D=2..6 exact Q).")


def build_Phi_bistoch_U(D):
    Z, O, s = QQuad(0, 0, 2), QQuad(1, 0, 2), QQuad(0, Fraction(1, 2), 2)
    H = mat_eye(D, Z, O)
    H[0][0] = s; H[0][1] = s; H[1][0] = s; H[1][1] = -s
    U = [[H[(i - 1) % D][j] for j in range(D)] for i in range(D)]
    return H, U


def check_theorem_3():
    Z, O, s = QQuad(0, 0, 2), QQuad(1, 0, 2), QQuad(0, Fraction(1, 2), 2)
    for D in [2, 3, 4, 5, 6]:
        H, U = build_Phi_bistoch_U(D)
        assert mat_mul(U, mat_T(U), Z) == mat_eye(D, Z, O)
        v = [O if i == D - 1 else Z for i in range(D)]
        piv = {}
        dims = []
        for m in range(1, 2 * D - 1):
            w = [sum((H[i][j] * v[j] for j in range(D)), Z) for i in range(D)]
            k = m - 1
            if D == 2:
                assert v == ([Z, O] if k == 0 else [s, s])
            else:
                if k <= D - 2:
                    assert w == [O if i == D - 1 - k else Z for i in range(D)]
                elif k <= 2 * D - 4:
                    assert w[1] == Z and w[0] != Z and w[D - 1 - (k - (D - 1))] == s
                else:
                    assert w[0] != Z and w[1] == s
            Pv = [[v[i] * v[j] for j in range(D)] for i in range(D)]
            for a in range(D):
                for b in range(D):
                    row = [Z] * (D * D)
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
            dims.append(D * D - len(piv))
            v = [sum((U[r][c] * v[r] for r in range(D)), Z) for c in range(D)]
        expected = [(D - m) ** 2 + m for m in range(1, D)] + [2 * D - 1 - m for m in range(D, 2 * D - 1)]
        assert dims == expected
    print("  OK Clean-room Theorem 3 (D=2..6 exact Q(sqrt(2))).")


def check_theorem_4():
    # 4A-B: Singular primitive bistochastic channels in Q(sqrt(6)):
    # sqrt(3)*K_a = S_D * ((sqrt(6)/2) E_a (+) I_{D-3}) has entries in Q(sqrt(6))!
    Z6, O6 = QQuad(0, 0, 6), QQuad(1, 0, 6)
    r6_half = QQuad(0, Fraction(1, 2), 6)  # sqrt(6)/2; square = 3/2
    E01 = [[Z6, O6, Z6], [-O6, Z6, Z6], [Z6, Z6, Z6]]
    E02 = [[Z6, Z6, O6], [Z6, Z6, Z6], [-O6, Z6, Z6]]
    E12 = [[Z6, Z6, Z6], [Z6, Z6, O6], [Z6, -O6, Z6]]
    for D, exp_w in [(3, 2), (4, 5), (5, 7)]:
        Ks = []
        for B in [E01, E02, E12]:
            T = mat_zero(D, D, Z6)
            for i in range(3):
                for j in range(3):
                    T[i][j] = r6_half * B[i][j]
            for i in range(3, D):
                T[i][i] = O6
            # Shift S_D * T
            Ks.append([T[(i - 1) % D] for i in range(D)])
        # Check sum K^T K = 3 I_D = sum K K^T (exact bistochasticity after dividing by sqrt(3))
        tp = mat_zero(D, D, Z6)
        un = mat_zero(D, D, Z6)
        for K in Ks:
            tp = mat_add(tp, mat_mul(mat_T(K), K, Z6))
            un = mat_add(un, mat_mul(K, mat_T(K), Z6))
        assert tp == mat_scale(QQuad(3, 0, 6), mat_eye(D, Z6, O6))
        assert un == mat_scale(QQuad(3, 0, 6), mat_eye(D, Z6, O6))
        # Check singular span on exact sample combinations
        for c1, c2, c3 in [(1, 2, -3), (5, -1, 7), (0, 3, 4)]:
            M = mat_add(mat_add(mat_scale(QQuad(c1, 0, 6), Ks[0]),
                                mat_scale(QQuad(c2, 0, 6), Ks[1])),
                        mat_scale(QQuad(c3, 0, 6), Ks[2]))
            assert exact_det(M, Z6, O6, lambda z: z.inv()) == Z6
        assert span_dim_field(D, Ks, exp_w - 1, Z6, O6, lambda z: z.inv()) < D * D
        assert span_dim_field(D, Ks, exp_w, Z6, O6, lambda z: z.inv()) == D * D

    # 4A: D = 6 imprimitive equality law S^5 = U S^4 = S^4 U over pure Q
    Z, O = Fraction(0), Fraction(1)
    B_Q = [[[Z, O, Z], [-O, Z, Z], [Z, Z, Z]],
           [[Z, Z, O], [Z, Z, Z], [-O, Z, Z]],
           [[Z, Z, Z], [Z, Z, O], [Z, -O, Z]]]
    Ks6 = []
    for B in B_Q:
        T = mat_zero(6, 6, Z)
        for blk in [0, 3]:
            for i in range(3):
                for j in range(3):
                    T[blk + i][blk + j] = B[i][j]
        Ks6.append([T[(i - 1) % 6] for i in range(6)])
    assert [span_dim_field(6, Ks6, k, Z, O, q_inv) for k in range(1, 7)] == [3, 9, 16, 18, 18, 18]

    # 4C: Exact Q(i) basis dets (D=2, 3), phased c_{D+m} (D=3..7), Brauer D=3..40
    Zi, Oi = Qi(0), Qi(1)
    for a, b in [(Qi(Fraction(3, 5), 0), Qi(Fraction(4, 5), 0)),
                 (Qi(Fraction(3, 5), 0), Qi(0, Fraction(4, 5)))]:
        Q0 = [[Oi, Zi], [Zi, Zi]]
        Q1 = mat_mul([[a], [b]], [[a.conj(), b.conj()]], Zi)
        M2 = [[M[i][j] for i in range(2) for j in range(2)] for M in [mat_eye(2, Zi, Oi), Q0, Q1, mat_mul(Q1, Q0, Zi)]]
        assert exact_det(M2, Zi, Oi, lambda z: z.inv()) == Qi(-a.norm2() * b.norm2())
        U3s = [[Zi, a, b.conj()], [Oi, Zi, Zi], [Zi, b, -a.conj()]]
        ws = [[[Oi], [Zi], [Zi]]]
        for _ in range(4):
            ws.append(mat_mul(U3s, ws[-1], Zi))
        Qs = [mat_mul(w, mat_H(w), Zi) for w in ws]
        B3 = [mat_eye(3, Zi, Oi), Qs[0], Qs[1], Qs[2], mat_mul(Qs[2], Qs[0], Zi),
              Qs[3], mat_mul(Qs[3], Qs[0], Zi), mat_mul(Qs[3], Qs[1], Zi), Qs[4]]
        d3 = exact_det([[M[i][j] for i in range(3) for j in range(3)] for M in B3], Zi, Oi, lambda z: z.inv())
        assert d3 == (-a * a * a) * Qi((a.norm2() ** 2) * (b.norm2() ** 4))

    for ph in [Oi, Qi(0, 1), Qi(-1, 0)]:
        a, b = Qi(Fraction(3, 5), 0), Qi(0, Fraction(4, 5))
        for D in [3, 4, 5, 6, 7]:
            Ustar = mat_zero(D, D, Zi)
            for j in range(D - 2):
                Ustar[j + 1][j] = Oi
            Ustar[0][D - 2] = a; Ustar[D - 1][D - 2] = b
            Ustar[0][D - 1] = ph * b.conj(); Ustar[D - 1][D - 1] = -(ph * a.conj())
            w = [[Oi if i == 0 else Zi] for i in range(D)]
            for d in range(1, 2 * D - 2):
                w = mat_mul(Ustar, w, Zi)
                if d <= D - 2:
                    assert w[0][0] == Zi
                elif d == D - 1:
                    assert w[0][0] == a
                else:
                    m = d - D
                    pp = Oi
                    for _ in range(m + 1):
                        pp = pp * ph
                    ap = Oi
                    for _ in range(m):
                        ap = ap * a.conj()
                    assert w[0][0] == pp * (Oi if m % 2 == 0 else -Oi) * ap * Qi(b.norm2())

    for D in range(3, 41):
        bound = D * D - 4 * D + 2
        for c in range(1, D - 1):
            d2 = math.gcd(c, D - 1)
            if 2 <= d2 < c:
                r1, r2 = c // d2, d2
                assert frobenius_exact([c, D - 1, D]) <= (D - 1) * (r1 - 1) + D * (r2 - 1) - c < bound

    # 4D: Non-bistochastic primitive CPTP plateau (D=4: [7,12,12,16]) and strict drop (D=5: [9,19,16,25])
    Z, O = Fraction(0), Fraction(1)
    for D_g, edges_g, exp_dims in [
        (4, [(1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (0, 2), (0, 3)], [7, 12, 12, 16]),
        (5, [(1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (0, 2), (0, 3), (0, 4)], [9, 19, 16, 25]),
    ]:
        outdeg = {j: sum(1 for _, c in edges_g if c == j) for j in range(D_g)}
        assert all(outdeg[j] >= 1 for j in range(D_g))
        row_sums = [sum(Fraction(1, outdeg[j]) for i, j in edges_g if i == r) for r in range(D_g)]
        assert any(rs != O for rs in row_sums)
        Ks_g = [[[O if (r == i and c == j) else Z for c in range(D_g)] for r in range(D_g)] for i, j in edges_g]
        assert [span_dim_field(D_g, Ks_g, k, Z, O, q_inv) for k in range(1, 5)] == exp_dims
    print("  OK Clean-room Theorem 4 (Q(sqrt(6)) singular channels, Q D=6, Q(i) basis/phased c_{D+m}, Brauer, D=4 plateau & D=5 drop).")


def check_theorem_5():
    # Part 1: Exact Q(sqrt(2)) rank trajectory of Phi_3^{bistoch}^t(|-><-|): 1->1->1->1->2->3
    Z2, O2 = QQuad(0, 0, 2), QQuad(1, 0, 2)
    half2 = QQuad(Fraction(1, 2), 0, 2)
    _, U3 = build_Phi_bistoch_U(3)
    Q3 = [[O2 if (i == 2 and j == 2) else Z2 for j in range(3)] for i in range(3)]
    P3 = mat_sub(mat_eye(3, Z2, O2), Q3)
    X = [[half2, -half2, Z2], [-half2, half2, Z2], [Z2, Z2, Z2]]
    ranks = [exact_rank(X, Z2, O2, lambda z: z.inv())]
    for _ in range(5):
        deph = mat_add(mat_mul(mat_mul(P3, X, Z2), P3, Z2), mat_mul(mat_mul(Q3, X, Z2), Q3, Z2))
        X = mat_mul(mat_mul(U3, deph, Z2), mat_T(U3), Z2)
        ranks.append(exact_rank(X, Z2, O2, lambda z: z.inv()))
    assert ranks == [1, 1, 1, 1, 2, 3]
    K1, K2 = mat_mul(U3, P3, Z2), mat_mul(U3, Q3, Z2)
    assert span_dim_field(3, [K1, K2], 4, Z2, O2, lambda z: z.inv()) < 9
    assert span_dim_field(3, [K1, K2], 5, Z2, O2, lambda z: z.inv()) == 9

    # Part 1 (general SU(3) kappa=4 chain over exact Q(i))
    Zi, Oi = Qi(0), Qi(1)
    for a, b in [(Qi(Fraction(3, 5), 0), Qi(Fraction(4, 5), 0)),
                 (Qi(0, Fraction(3, 5)), Qi(Fraction(4, 5), 0)),
                 (Qi(Fraction(3, 13), Fraction(4, 13)), Qi(Fraction(12, 13), 0))]:
        Ustar_s = [[Zi, a, b.conj()], [Oi, Zi, Zi], [Zi, b, -a.conj()]]
        U_s = mat_H(Ustar_s)
        assert mat_mul(U_s, Ustar_s, Zi) == mat_eye(3, Zi, Oi)
        Q0_s = [[Oi if i == j == 0 else Zi for j in range(3)] for i in range(3)]
        P0_s = mat_sub(mat_eye(3, Zi, Oi), Q0_s)
        # Orbit of |w1><w1| hits rank 3 at step 5 (ranks: 1->1->1->1->2->3)
        X_s = mat_zero(3, 3, Zi); X_s[1][1] = Oi
        rks_s = [exact_rank(X_s, Zi, Oi, lambda z: z.inv())]
        for _ in range(5):
            deph = mat_add(mat_mul(mat_mul(P0_s, X_s, Zi), P0_s, Zi), mat_mul(mat_mul(Q0_s, X_s, Zi), Q0_s, Zi))
            X_s = mat_mul(mat_mul(U_s, deph, Zi), Ustar_s, Zi)
            rks_s.append(exact_rank(X_s, Zi, Oi, lambda z: z.inv()))
        assert rks_s == [1, 1, 1, 1, 2, 3], f"SU(3) kappa=4 Q(i) ranks: {rks_s}"

    # Part 2: Exact Q replays of Lemma B2, Lemma B3 (Congruence Forms I & II, incl. skew mu=-1!), Lemma B4
    Z, O = Fraction(0), Fraction(1)
    so3 = [[[Z, O, Z], [-O, Z, Z], [Z, Z, Z]],
           [[Z, Z, O], [Z, Z, Z], [-O, Z, Z]],
           [[Z, Z, Z], [Z, Z, O], [Z, -O, Z]]]
    for G in [[[O, Fraction(2), Z], [Z, O, Fraction(3)], [O, Z, O]],
              [[Fraction(2), -O, Fraction(3)], [O, Fraction(4), Z], [-Fraction(2), O, Fraction(5)]]]:
        rows = [[M[i][j] for i in range(3) for j in range(3)]
                for Ka in so3 for Kb in so3 for M in [mat_mul(mat_mul(Ka, G, Z), Kb, Z)]]
        assert exact_det(rows, Z, O, q_inv) == Fraction(2) * (exact_det(G, Z, O, q_inv) ** 3)

    w1_c = ["1111", "1112", "1121", "1211", "1212", "1221", "2111", "2112", "2121"]
    w2_c = ["2222", "2221", "2212", "2122", "2121", "2112", "1222", "1221", "1212"]
    wa_c = ["1121", "1122", "1212", "1221", "1222", "2112", "2121", "2122", "2212"]
    def word_eval(A1, A2, w):
        X = mat_eye(3, Z, O)
        for ch in w:
            X = mat_mul(X, A1 if ch == "1" else A2, Z)
        return X

    # Congruence Form I (including mu = -1 skew-symmetric, mu = 1 symmetric, mu = 3 generic!)
    for mu in [Fraction(-1), Fraction(1), Fraction(3), Fraction(-2, 3)]:
        for a1, a2 in [(Fraction(2), Fraction(3)), (Fraction(0), Fraction(5)), (Fraction(7), Fraction(0))]:
            A1 = [[a1, Z, O], [O, Z, Z], [Z, Z, Z]]
            A2 = [[a2, mu, Z], [Z, Z, Z], [O, Z, Z]]
            r1 = [[M[i][j] for i in range(3) for j in range(3)] for w in w1_c for M in [word_eval(A1, A2, w)]]
            r2 = [[M[i][j] for i in range(3) for j in range(3)] for w in w2_c for M in [word_eval(A1, A2, w)]]
            assert exact_det(r1, Z, O, q_inv) == (a1 ** 12) * (mu ** 6)
            assert exact_det(r2, Z, O, q_inv) == (a2 ** 12) * (mu ** 6)
    # Congruence Form II
    for a1, a2 in [(Fraction(2), Fraction(3)), (Fraction(0), Fraction(5))]:
        A1 = [[a1, Z, O], [O, Z, Z], [Z, Z, Z]]
        A2 = [[a2, -O, O], [Z, Z, Z], [O, Z, Z]]
        r1 = [[M[i][j] for i in range(3) for j in range(3)] for w in w1_c for M in [word_eval(A1, A2, w)]]
        assert exact_det(r1, Z, O, q_inv) == a1 ** 12
        if a1 == 0:
            ra = [[M[i][j] for i in range(3) for j in range(3)] for w in wa_c for M in [word_eval(A1, A2, w)]]
            assert exact_det(ra, Z, O, q_inv) == a2 ** 4

    # Lemma B4 critical curve S^5 7x7 minor == -1/c3
    w5_7 = ["11111", "11112", "11121", "11211", "12111", "21111", "21112"]
    cols7 = [0, 1, 2, 3, 4, 6, 7]
    for c3 in [Fraction(1), Fraction(2), Fraction(-3, 5)]:
        M_cr = [[Z, Z, O], [O, Z, Fraction(1) / c3], [Z, O, Z]]
        N_cr = [[Z, O, c3], [Z, Z, Z], [Z, Z, Z]]
        sub7 = [[M[i // 3][i % 3] for i in cols7] for w in w5_7 for M in [word_eval(M_cr, N_cr, w)]]
        assert exact_det(sub7, Z, O, q_inv) == -Fraction(1) / c3
    print("  OK Clean-room Theorem 5 (exact Q(sqrt(2)) q=5, Q(i) SU(3) kappa=4 chains, exact Q Lemma B2/B3 Congruence I-II/B4).")


def check_theorem_6():
    # Exact Q(i) multi-parameter verification of Theorem 6: Case 5a, Option 6A, Option 6B(iii) both U e3 = u1 branches!
    Zi, Oi = Qi(0), Qi(1)
    for (c, s, ph) in [(Qi(Fraction(3, 5), 0), Qi(Fraction(4, 5), 0), Oi),
                       (Qi(Fraction(3, 5), 0), Qi(0, Fraction(4, 5)), Qi(0, 1)),
                       (Qi(Fraction(5, 13), 0), Qi(Fraction(-12, 13), 0), Qi(-1, 0))]:
        # Case 5a (M_2 + M_2, kappa = 5): rank trajectory 1->1->1->1->2->3->4 on |e2><e2|
        Uh = [[Zi, Zi, c, ph * s.conj()], [Oi, Zi, Zi, Zi], [Zi, Oi, Zi, Zi], [Zi, Zi, s, -(ph * c.conj())]]
        U = mat_H(Uh)
        assert mat_mul(U, Uh, Zi) == mat_eye(4, Zi, Oi)
        P1 = [[Oi if i == j and i < 2 else Zi for j in range(4)] for i in range(4)]
        P2 = [[Oi if i == j and i >= 2 else Zi for j in range(4)] for i in range(4)]
        X = mat_zero(4, 4, Zi); X[2][2] = Oi
        rks = []
        for _ in range(7):
            deph = mat_add(mat_mul(mat_mul(P1, X, Zi), P1, Zi), mat_mul(mat_mul(P2, X, Zi), P2, Zi))
            X = mat_mul(mat_mul(U, deph, Zi), Uh, Zi)
            rks.append(exact_rank(X, Zi, Oi, lambda z: z.inv()))
        assert rks == [1, 1, 1, 1, 2, 3, 4], f"Case 5a ranks: {rks}"

        # Option 6A (M_2 + C + C, kappa = 5): rank trajectory 1->1->1->1->2->3->4 on |e0><e0|
        Uh6 = [[Zi, Zi, Oi, Zi], [c, ph * s.conj(), Zi, Zi], [Zi, Zi, Zi, Oi], [s, -(ph * c.conj()), Zi, Zi]]
        U6 = mat_H(Uh6)
        assert mat_mul(U6, Uh6, Zi) == mat_eye(4, Zi, Oi)
        E01 = [[Oi if i == j and i < 2 else Zi for j in range(4)] for i in range(4)]
        E2 = [[Oi if i == j == 2 else Zi for j in range(4)] for i in range(4)]
        E3 = [[Oi if i == j == 3 else Zi for j in range(4)] for i in range(4)]
        X = mat_zero(4, 4, Zi); X[0][0] = Oi
        rks6 = []
        for _ in range(7):
            deph = mat_add(mat_add(mat_mul(mat_mul(E01, X, Zi), E01, Zi),
                                   mat_mul(mat_mul(E2, X, Zi), E2, Zi)),
                           mat_mul(mat_mul(E3, X, Zi), E3, Zi))
            X = mat_mul(mat_mul(U6, deph, Zi), Uh6, Zi)
            rks6.append(exact_rank(X, Zi, Oi, lambda z: z.inv()))
        assert rks6 == [1, 1, 1, 1, 2, 3, 4], f"Option 6A ranks: {rks6}"

        # Option 6B(iii) Branch (a): U e3 = u1, U u1 = u0 -> rank jumps 1->1->1->2->3 (Delta_2 = 1!)
        Ua = [[Zi, Oi, Zi, Zi], [Zi, Zi, Zi, Oi], [c, Zi, ph * s.conj(), Zi], [s, Zi, -(ph * c.conj()), Zi]]
        Uah = mat_H(Ua)
        assert mat_mul(Uah, Ua, Zi) == mat_eye(4, Zi, Oi)
        X = mat_zero(4, 4, Zi); X[3][3] = Oi
        rksa = []
        for _ in range(6):
            deph = mat_add(mat_add(mat_mul(mat_mul(E01, X, Zi), E01, Zi),
                                   mat_mul(mat_mul(E2, X, Zi), E2, Zi)),
                           mat_mul(mat_mul(E3, X, Zi), E3, Zi))
            X = mat_mul(mat_mul(Ua, deph, Zi), Uah, Zi)
            rksa.append(exact_rank(X, Zi, Oi, lambda z: z.inv()))
        assert rksa[:5] == [1, 1, 1, 2, 3], f"Option 6B(iii)a ranks: {rksa}"

        # Option 6B(iii) Branch (b): U e3 = u1, U u1 = e2 -> rank jumps 1->1->1->2->3 (Delta_2 = 1!)
        Ub = [[ph * s.conj(), Zi, c, Zi], [Zi, Zi, Zi, Oi], [Zi, Oi, Zi, Zi], [-(ph * c.conj()), Zi, s, Zi]]
        Ubh = mat_H(Ub)
        assert mat_mul(Ubh, Ub, Zi) == mat_eye(4, Zi, Oi)
        X = mat_zero(4, 4, Zi); X[3][3] = Oi
        rksb = []
        for _ in range(6):
            deph = mat_add(mat_add(mat_mul(mat_mul(E01, X, Zi), E01, Zi),
                                   mat_mul(mat_mul(E2, X, Zi), E2, Zi)),
                           mat_mul(mat_mul(E3, X, Zi), E3, Zi))
            X = mat_mul(mat_mul(Ub, deph, Zi), Ubh, Zi)
            rksb.append(exact_rank(X, Zi, Oi, lambda z: z.inv()))
        assert rksb[:5] == [1, 1, 1, 2, 3], f"Option 6B(iii)b ranks: {rksb}"

        # Rank-2 (2,1,1)-block Schur multiplier C_rk2 = [[1,-1/2,-1/2],[-1/2,1,-1/2],[-1/2,-1/2,1]] live channel orbits!
        mhalf = Qi(Fraction(-1, 2), 0)
        C_mask = [[Oi, Oi, mhalf, mhalf],
                  [Oi, Oi, mhalf, mhalf],
                  [mhalf, mhalf, Oi, mhalf],
                  [mhalf, mhalf, mhalf, Oi]]
        def psi_rk2_qi(M):
            return [[C_mask[i][j] * M[i][j] for j in range(4)] for i in range(4)]
        X = mat_zero(4, 4, Zi); X[0][0] = Oi
        rks6_rk2 = []
        for _ in range(7):
            X = mat_mul(mat_mul(U6, psi_rk2_qi(X), Zi), Uh6, Zi)
            rks6_rk2.append(exact_rank(X, Zi, Oi, lambda z: z.inv()))
        assert rks6_rk2 == [1, 1, 1, 1, 2, 3, 4], f"Option 6A rank-2 C ranks: {rks6_rk2}"
        for U_br, Uh_br in [(Ua, Uah), (Ub, Ubh)]:
            X = mat_zero(4, 4, Zi); X[3][3] = Oi
            rks_br = []
            for _ in range(5):
                X = mat_mul(mat_mul(U_br, psi_rk2_qi(X), Zi), Uh_br, Zi)
                rks_br.append(exact_rank(X, Zi, Oi, lambda z: z.inv()))
            assert rks_br == [1, 1, 1, 2, 3], f"Option 6B(iii) rank-2 C ranks: {rks_br}"

    # Exact Q(sqrt(2)) verification of q(Phi_4^{bistoch}) = i(Phi_4^{bistoch}) = w(Phi_4^{bistoch}) = 8
    Z2, O2 = QQuad(0, 0, 2), QQuad(1, 0, 2)
    half2 = QQuad(Fraction(1, 2), 0, 2)
    _, U4 = build_Phi_bistoch_U(4)
    Q4 = [[O2 if (i == 3 and j == 3) else Z2 for j in range(4)] for i in range(4)]
    P4 = mat_sub(mat_eye(4, Z2, O2), Q4)
    X4 = mat_zero(4, 4, Z2)
    X4[0][0] = half2; X4[0][1] = -half2; X4[1][0] = -half2; X4[1][1] = half2
    rks_b4 = [exact_rank(X4, Z2, O2, lambda z: z.inv())]
    for _ in range(8):
        deph = mat_add(mat_mul(mat_mul(P4, X4, Z2), P4, Z2), mat_mul(mat_mul(Q4, X4, Z2), Q4, Z2))
        X4 = mat_mul(mat_mul(U4, deph, Z2), mat_T(U4), Z2)
        rks_b4.append(exact_rank(X4, Z2, O2, lambda z: z.inv()))
    assert rks_b4 == [1, 1, 1, 1, 1, 1, 2, 3, 4], f"Phi_4^bistoch ranks: {rks_b4}"
    K4_1, K4_2 = mat_mul(U4, P4, Z2), mat_mul(U4, Q4, Z2)
    dims_b4 = [span_dim_field(4, [K4_1, K4_2], k, Z2, O2, lambda z: z.inv()) for k in range(1, 9)]
    assert dims_b4 == [2, 3, 4, 6, 9, 13, 15, 16], f"Phi_4^bistoch span dims: {dims_b4}"

    # Exhaustive classical D=4 doubly-stochastic (Birkhoff) maximum exponent = 5 (confirming Lewin 1974)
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
    prim_cnt, max_ds = 0, 0
    for m in all_masks:
        cur = m
        for k in range(1, 16):
            if cur == 0xFFFF:
                prim_cnt += 1
                if k > max_ds:
                    max_ds = k
                break
            out = 0
            for r in range(4):
                ra = (cur >> (4 * r)) & 0xF
                for c_i in range(4):
                    colb = (((m >> c_i) & 1) | (((m >> (4 + c_i)) & 1) << 1)
                            | (((m >> (8 + c_i)) & 1) << 2) | (((m >> (12 + c_i)) & 1) << 3))
                    if ra & colb:
                        out |= 1 << (4 * r + c_i)
            cur = out
    assert prim_cnt == 7229 and max_ds == 5
    print("  OK Clean-room Theorem 6 (exact Q(i) Case 5a/6A/6B(iii) + rank-2 C orbits, exact Q(sqrt(2)) q(Phi_4^{bistoch})=w=8, Birkhoff D=4 max=5).")


def check_mutations():
    Z, O = Fraction(0), Fraction(1)
    caught = 0
    # M1: Ekblad false bound
    try:
        half = Fraction(1, 2)
        A2, Bs2 = [[Z, Z], [O, Z]], [[Z, O], [Z, O]]
        p0 = [[half, -half], [-half, half]]
        f = lambda X: mat_add(mat_mul(mat_mul(mat_T(A2), X, Z), A2, Z),
                              mat_scale(half, mat_mul(mat_mul(mat_T(Bs2), X, Z), Bs2, Z)))
        assert is_pos_def_Q(f(f(p0)))
    except AssertionError:
        caught += 1
    # M2: Thm 1C ball-preservation fails under perturbed shift
    try:
        Rz = [[Fraction(-4, 5), Fraction(3, 5), Z], [Fraction(-3, 5), Fraction(-4, 5), Z], [Z, Z, O]]
        E0 = [[Fraction(4, 5), Z, Z], [Z, Fraction(4, 5), Z], [Z, Z, Z]]
        Rx = [[O, Z, Z], [Z, Z, -O], [Z, O, Z]]
        M = mat_mul(mat_mul(Rx, E0, Z), Rz, Z)
        out = [M[r][0] + ([Z, Fraction(-4, 5), Z])[r] for r in range(3)]
        assert sum(x * x for x in out) <= O
    except AssertionError:
        caught += 1
    # M3: Thm 2 false claim E_4^{12}(|0><0|) > 0
    try:
        half = Fraction(1, 2)
        A = [[O if i == j + 1 else Z for j in range(4)] for i in range(4)]
        Bs = [[O if (i in (0, 1) and j == 3) else Z for j in range(4)] for i in range(4)]
        X = mat_zero(4, 4, Z); X[0][0] = O
        for _ in range(12):
            X = mat_add(mat_mul(mat_mul(A, X, Z), mat_T(A), Z),
                        mat_scale(half, mat_mul(mat_mul(Bs, X, Z), mat_T(Bs), Z)))
        assert is_pos_def_Q(X)
    except AssertionError:
        caught += 1
    # M4: Thm 3 false claim Phi_4^{bistoch} collapses at m = 5
    try:
        Z2, O2 = QQuad(0, 0, 2), QQuad(1, 0, 2)
        _, U4 = build_Phi_bistoch_U(4)
        v = [O2 if i == 3 else Z2 for i in range(4)]
        piv = {}
        for _ in range(5):
            Pv = [[v[i] * v[j] for j in range(4)] for i in range(4)]
            for a in range(4):
                for b in range(4):
                    row = [Z2] * 16
                    for c in range(4):
                        row[a * 4 + c] = row[a * 4 + c] + Pv[c][b]
                        row[c * 4 + b] = row[c * 4 + b] - Pv[a][c]
                    for col, prow in piv.items():
                        if row[col]:
                            f = row[col]
                            row = [row[k] - f * prow[k] for k in range(16)]
                    lead = next((k for k in range(16) if row[k]), -1)
                    if lead != -1:
                        inv_l = row[lead].inv()
                        piv[lead] = [x * inv_l for x in row]
            v = [sum((U4[r][c] * v[r] for r in range(4)), Z2) for c in range(4)]
        assert 16 - len(piv) == 1
    except AssertionError:
        caught += 1
    # M5: Thm 4C naive minimal-coprime-subset claim fails on {6, 9, 10}
    try:
        S10 = [6, 9, 10]
        alt = [sub for r in range(1, 4) for sub in itertools.combinations(S10, r)
               if math.gcd(*sub) == 1 and set(sub) != {9, 10}
               and all(math.gcd(*p) > 1 for p in itertools.combinations(sub, len(sub) - 1))]
        assert len(alt) > 0
    except AssertionError:
        caught += 1
    # M6: Thm 5 Part 1 false claim Phi_3^{bistoch}^4(|-><-|) has rank 3
    try:
        Z2, O2, half2 = QQuad(0, 0, 2), QQuad(1, 0, 2), QQuad(Fraction(1, 2), 0, 2)
        _, U3 = build_Phi_bistoch_U(3)
        Q3 = [[O2 if (i == 2 and j == 2) else Z2 for j in range(3)] for i in range(3)]
        P3 = mat_sub(mat_eye(3, Z2, O2), Q3)
        X = [[half2, -half2, Z2], [-half2, half2, Z2], [Z2, Z2, Z2]]
        for _ in range(4):
            deph = mat_add(mat_mul(mat_mul(P3, X, Z2), P3, Z2), mat_mul(mat_mul(Q3, X, Z2), Q3, Z2))
            X = mat_mul(mat_mul(U3, deph, Z2), mat_T(U3), Z2)
        assert exact_rank(X, Z2, O2, lambda z: z.inv()) == 3
    except AssertionError:
        caught += 1
    # M7: Thm 5 Part 2 Congruence Form I vanishes when mu = 0
    try:
        A1 = [[Fraction(2), Z, O], [O, Z, Z], [Z, Z, Z]]
        A2 = [[Fraction(3), Z, Z], [Z, Z, Z], [O, Z, Z]]
        w1_c = ["1111", "1112", "1121", "1211", "1212", "1221", "2111", "2112", "2121"]
        def we(w):
            X = mat_eye(3, Z, O)
            for ch in w:
                X = mat_mul(X, A1 if ch == "1" else A2, Z)
            return X
        assert exact_det([[M[i][j] for i in range(3) for j in range(3)] for w in w1_c for M in [we(w)]], Z, O, q_inv) != Z
    except AssertionError:
        caught += 1
    # M8: Thm 6 Case 5a fails to hit rank 4 at step 6
    try:
        Zi, Oi = Qi(0), Qi(1)
        c, s = Qi(Fraction(3, 5), 0), Qi(Fraction(4, 5), 0)
        Uh = [[Zi, Zi, c, s], [Oi, Zi, Zi, Zi], [Zi, Oi, Zi, Zi], [Zi, Zi, s, -c]]
        U = mat_H(Uh)
        P1 = [[Oi if i == j and i < 2 else Zi for j in range(4)] for i in range(4)]
        P2 = [[Oi if i == j and i >= 2 else Zi for j in range(4)] for i in range(4)]
        X = mat_zero(4, 4, Zi); X[2][2] = Oi
        for _ in range(6):
            deph = mat_add(mat_mul(mat_mul(P1, X, Zi), P1, Zi), mat_mul(mat_mul(P2, X, Zi), P2, Zi))
            X = mat_mul(mat_mul(U, deph, Zi), Uh, Zi)
        assert exact_rank(X, Zi, Oi, lambda z: z.inv()) == 4
    except AssertionError:
        caught += 1
    # M9: Thm 4D false claim that every primitive CPTP channel has nondecreasing dim(S^k)
    try:
        edges5 = [(1, 0), (2, 0), (3, 0), (4, 0), (0, 1), (1, 1), (0, 2), (0, 3), (0, 4)]
        Ks5 = [[[O if (r == i and c == j) else Z for c in range(5)] for r in range(5)] for i, j in edges5]
        assert span_dim_field(5, Ks5, 3, Z, O, q_inv) >= span_dim_field(5, Ks5, 2, Z, O, q_inv)
    except AssertionError:
        caught += 1
    # M10: Thm 6 false claim that Phi_4^{bistoch}^7(|-><-|_{01}) already has rank 4
    try:
        Z2, O2, half2 = QQuad(0, 0, 2), QQuad(1, 0, 2), QQuad(Fraction(1, 2), 0, 2)
        _, U4 = build_Phi_bistoch_U(4)
        Q4 = [[O2 if (i == 3 and j == 3) else Z2 for j in range(4)] for i in range(4)]
        P4 = mat_sub(mat_eye(4, Z2, O2), Q4)
        X4 = mat_zero(4, 4, Z2)
        X4[0][0] = half2; X4[0][1] = -half2; X4[1][0] = -half2; X4[1][1] = half2
        for _ in range(7):
            deph = mat_add(mat_mul(mat_mul(P4, X4, Z2), P4, Z2), mat_mul(mat_mul(Q4, X4, Z2), Q4, Z2))
            X4 = mat_mul(mat_mul(U4, deph, Z2), mat_T(U4), Z2)
        assert exact_rank(X4, Z2, O2, lambda z: z.inv()) == 4
    except AssertionError:
        caught += 1
    assert caught == 10
    print(f"  OK Clean-room Mutations: {caught}/10 falsified claims raised AssertionError.")


if __name__ == "__main__":
    print("=== ZERO-DEPENDENCY STDLIB VERIFICATION SUITE (THEOREMS 1-6) ===")
    check_theorem_1()
    check_theorem_2()
    check_theorem_3()
    check_theorem_4()
    check_theorem_5()
    check_theorem_6()
    check_mutations()
    print("\nVERIFICATION COMPLETE: All stdlib checks and 10/10 mutation tests succeeded (exit 0).")
