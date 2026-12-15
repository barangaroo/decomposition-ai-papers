"""Independent constructions of the target algebras (exact integer arithmetic, stdlib only).
Audit group F_nonassoc, 2026-11-25. Written from textbook definitions; no project code imported.

Convention: T[(i,j,k)] = coefficient of e_k in e_i * e_j   (bilinear map (x,y) -> x*y).
"""
from fractions import Fraction
from itertools import product


# ---------------- Cayley-Dickson (Baez convention) ----------------
# (a,b)(c,d) = (a c - conj(d) b, d a + b conj(c)),  conj(a,b) = (conj a, -b)
def cd_mul(x, y):
    n = len(x)
    if n == 1:
        return [x[0] * y[0]]
    h = n // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    p1 = cd_mul(a, c)
    p2 = cd_mul(cd_conj(d), b)
    p3 = cd_mul(d, a)
    p4 = cd_mul(b, cd_conj(c))
    return [u - v for u, v in zip(p1, p2)] + [u + v for u, v in zip(p3, p4)]


def cd_conj(x):
    if len(x) == 1:
        return list(x)
    h = len(x) // 2
    return cd_conj(x[:h]) + [-t for t in x[h:]]


def tensor_from_mul(mul, n):
    T = {}
    for i in range(n):
        ei = [1 if t == i else 0 for t in range(n)]
        for j in range(n):
            ej = [1 if t == j else 0 for t in range(n)]
            z = mul(ei, ej)
            for k, v in enumerate(z):
                if v:
                    T[(i, j, k)] = v
    return T


def octonions_cd():
    return tensor_from_mul(cd_mul, 8)


def sedenions_cd():
    return tensor_from_mul(cd_mul, 16)


# ---------------- Octonions from an oriented Fano plane ----------------
FANO_STATED = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]


def octonions_fano(triples=FANO_STATED):
    T = {(0, 0, 0): 1}
    for i in range(1, 8):
        T[(0, i, i)] = 1
        T[(i, 0, i)] = 1
        T[(i, i, 0)] = -1
    for a, b, c in triples:
        for (x, y, z) in [(a, b, c), (b, c, a), (c, a, b)]:
            T[(x, y, z)] = 1
            T[(y, x, z)] = -1
    return T


def cross7_from_oct(Toct):
    """x cross y = Im(x y) for x,y in Im(O); basis e1..e7 -> indices 0..6."""
    return {(i - 1, j - 1, k - 1): v for (i, j, k), v in Toct.items() if i and j and k}


# ---------------- Split octonions: Zorn vector matrices ----------------
def _cross(p, q):
    return [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]]


def zorn_mul(x, y, sgn=1):
    """Zorn: [[a,u],[v,b]] * [[c,w],[z,d]] =
       [[ac + u.z, a w + d u + s v x z], [c v + b z - s u x w, v.w + b d]]   (s=+-1; textbook uses s=-1 or +1)
    basis order [a, b, u1,u2,u3, v1,v2,v3]."""
    a, b, u, v = x[0], x[1], x[2:5], x[5:8]
    c, d, w, z = y[0], y[1], y[2:5], y[5:8]
    vz = _cross(v, z)
    uw = _cross(u, w)
    na = a * c + sum(p * q for p, q in zip(u, z))
    nb = sum(p * q for p, q in zip(v, w)) + b * d
    nu = [a * w[t] + d * u[t] + sgn * vz[t] for t in range(3)]
    nv = [c * v[t] + b * z[t] - sgn * uw[t] for t in range(3)]
    return [na, nb] + nu + nv


def zorn(sgn=1):
    return tensor_from_mul(lambda x, y: zorn_mul(x, y, sgn), 8)


# ---------------- sl3 Chevalley basis ----------------
def _E(r, c):
    M = [[0] * 3 for _ in range(3)]
    M[r][c] = 1
    return M


def _madd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(3)] for i in range(3)]


def _mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


SL3_BASIS = [
    _madd(_E(0, 0), _E(1, 1), -1),  # h1
    _madd(_E(1, 1), _E(2, 2), -1),  # h2
    _E(0, 1), _E(1, 2), _E(0, 2),   # e12 e23 e13
    _E(1, 0), _E(2, 1), _E(2, 0),   # e21 e32 e31
]


def sl3_coords(M):
    assert sum(M[i][i] for i in range(3)) == 0
    c = [M[0][0], -M[2][2], M[0][1], M[1][2], M[0][2], M[1][0], M[2][1], M[2][0]]
    R = [[0] * 3 for _ in range(3)]
    for t in range(8):
        for i in range(3):
            for j in range(3):
                R[i][j] += c[t] * SL3_BASIS[t][i][j]
    assert R == M
    return c


def sl3():
    T = {}
    for i in range(8):
        for j in range(8):
            br = _madd(_mm(SL3_BASIS[i], SL3_BASIS[j]), _mm(SL3_BASIS[j], SL3_BASIS[i]), -1)
            for k, v in enumerate(sl3_coords(br)):
                if v:
                    T[(i, j, k)] = v
    return T


# ---------------- Jordan product AB+BA on 3x3 (full matrix algebra) ----------------
def jordan_full(n=3):
    """basis E_rc in row-major order (index r*n+c); T = coefficient of E_ik in (E_ab E_cd + E_cd E_ab)."""
    T = {}
    N = n * n
    for p in range(N):
        a, b = divmod(p, n)
        for q in range(N):
            c, d = divmod(q, n)
            if b == c:
                T[(p, q, a * n + d)] = T.get((p, q, a * n + d), 0) + 1
            if d == a:
                T[(p, q, c * n + b)] = T.get((p, q, c * n + b), 0) + 1
    return {k: v for k, v in T.items() if v}


# ---------------- generic helpers ----------------
def mul_from_tensor(T, n):
    def m(x, y):
        z = [0] * n
        for (i, j, k), v in T.items():
            if x[i] and y[j]:
                z[k] += v * x[i] * y[j]
        return z
    return m


def is_alternative(T, n):
    """exact: associator (e_i,e_j,e_k) is alternating  <=> (x,x,y)=(y,x,x)=0 identically (char 0)."""
    m = mul_from_tensor(T, n)
    E = [[1 if t == i else 0 for t in range(n)] for i in range(n)]
    def ass(x, y, z):
        return [p - q for p, q in zip(m(m(x, y), z), m(x, m(y, z)))]
    A = {}
    for i, j, k in product(range(n), repeat=3):
        A[(i, j, k)] = ass(E[i], E[j], E[k])
    for i, j, k in product(range(n), repeat=3):
        # alternating: A(i,j,k) = -A(j,i,k) = -A(i,k,j)
        if any(p + q for p, q in zip(A[(i, j, k)], A[(j, i, k)])):
            return False
        if any(p + q for p, q in zip(A[(i, j, k)], A[(i, k, j)])):
            return False
    return True


def signed_perm_iso(T1, T2, n, fixed0=True):
    """Search a signed permutation P (e_i -> s_i e_{p(i)}) with P(T1) = T2 (unit e0 fixed). Backtracking."""
    best = None
    idx = list(range(1, n)) if fixed0 else list(range(n))
    def check(assign):
        # all products among assigned basis elements must map consistently
        for (i, j, k), v in T1.items():
            if i in assign and j in assign and k in assign:
                pi, si = assign[i]; pj, sj = assign[j]; pk, sk = assign[k]
                if T2.get((pi, pj, pk), 0) != si * sj * sk * v:
                    return False
        # also images of products must not have extra terms
        for i in assign:
            for j in assign:
                pi, si = assign[i]; pj, sj = assign[j]
                for (a, b, c), v in T2.items():
                    if a == pi and b == pj:
                        # find k with assign[k][0]==c
                        ks = [k for k in assign if assign[k][0] == c]
                        if ks:
                            k = ks[0]
                            if T1.get((i, j, k), 0) * si * sj * assign[k][1] != v:
                                return False
        return True
    def rec(pos, assign, used):
        if pos == len(idx):
            return dict(assign)
        i = idx[pos]
        for p in range(n):
            if p in used:
                continue
            for s in (1, -1):
                assign[i] = (p, s)
                if check(assign):
                    used.add(p)
                    r = rec(pos + 1, assign, used)
                    if r:
                        return r
                    used.discard(p)
                del assign[i]
        return None
    start = {0: (0, 1)} if fixed0 else {}
    return rec(0, start, {0} if fixed0 else set())


def apply_signed_perm(T, P):
    return {(P[i][0], P[j][0], P[k][0]): v * P[i][1] * P[j][1] * P[k][1] for (i, j, k), v in T.items()}
