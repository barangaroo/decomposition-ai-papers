"""Spaces S_a as functions on random flags modulo the prime 1000003.
S_a is spanned by l(p)^m l(i_a q)^d for linear forms l, with p, q the k- and (k+1)-vectors of a flag.
Kinds: A all flags, C isotropic for an alternating form, B isotropic for a symmetric form (any dimension)."""
import itertools, sys
from math import comb
import numpy as np
if not __debug__:
    sys.exit("Run without -O.")
P = 1000003
REVERSE = False                     # deliberate error used by the controls: contract with the reversed label
def rref(M):
    M = M.copy() % P; r = 0; piv = []
    for c in range(M.shape[1]):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        j = r + nz[0]; M[[r, j]] = M[[j, r]]
        M[r] = M[r] * pow(int(M[r, c]), P-2, P) % P
        f = M[:, c].copy(); f[r] = 0; ix = np.nonzero(f)[0]
        M[ix] = (M[ix] - f[ix, None] * M[r]) % P
        piv.append(c); r += 1
        if r == M.shape[0]: break
    return M[:r], piv
def ann(B):
    R, piv = rref(B); n = B.shape[1]; free = [c for c in range(n) if c not in set(piv)]
    A = np.zeros((len(free), n), dtype=np.int64)
    for i, c in enumerate(free):
        A[i, c] = 1; A[i, piv] = (-R[:, c]) % P
    return A
def det(M):
    M = [[int(v) % P for v in r] for r in M]; n = len(M); s = 1
    for c in range(n):
        j = next((j for j in range(c, n) if M[j][c]), None)
        if j is None: return 0
        if j != c: M[c], M[j] = M[j], M[c]; s = -s
        s = s * M[c][c] % P; iv = pow(M[c][c], P-2, P)
        for j in range(c+1, n):
            f = M[j][c] * iv % P
            M[j] = [(x - f*y) % P for x, y in zip(M[j], M[c])]
    return s % P
def powm(a, e):
    r = np.ones_like(a)
    for _ in range(e): r = r * a % P
    return r
def inv(M):
    n = len(M); R, piv = rref(np.hstack([M, np.eye(n, dtype=np.int64)])); assert piv == list(range(n)); return R[:, n:]
def gram(kind, n):
    h = n//2; J = np.zeros((n, n), dtype=np.int64)
    for i in range(h): J[i, i+h] = 1; J[i+h, i] = P-1 if kind == 'C' else 1
    if n % 2: J[-1, -1] = 1
    return J
def frames(kind, n, k, cnt, rng):
    if kind == "A": return [rng.integers(0, P, (k+1, n)) for _ in range(cnt)]
    J = gram(kind, n); Ji = inv(J); I = np.eye(n, dtype=np.int64); out = []
    for _ in range(cnt):
        A = rng.integers(0, P, (n, n)); A = (A + A.T) % P if kind == 'C' else (A - A.T) % P
        X = Ji @ A % P                       # X^T J + J X = 0
        g = inv((I - X) % P) @ ((I + X) % P) % P
        assert ((g.T @ J % P @ g - J) % P == 0).all()
        out.append(g.T[:k+1])                # images of the isotropic e_1..e_{k+1}
    return out
def run(kind, n, k, m, d, labelsets, seed=1):
    """dim V and, for each named label list, the dimensions of the intersections of its initial segments.
    At span dimension k+1 it also asserts that the explicit space K_L is contained in the intersection."""
    rng = np.random.default_rng(seed)
    I = list(itertools.combinations(range(n), k)); Q = list(itertools.combinations(range(n), k+1))
    pos = {s: i for i, s in enumerate(I)}
    def data(F):
        p = np.array([[det(f[:k][:, list(s)]) for s in I] for f in F])
        q = np.array([[det(f[:, list(s)]) for s in Q] for f in F]); return p, q
    def contract(q, a):
        z = np.zeros((len(q), len(I)), dtype=np.int64)
        for j, s in enumerate(Q):
            for t, c in enumerate(s):
                i = pos[s[:t]+s[t+1:]]; z[:, i] = (z[:, i] + (-1)**t * int(a[c]) * q[:, j]) % P
        return z
    def minors(B, sets, r):               # values of the r-forms on the rows of B
        return np.array([det(B[:, list(s)]) for s in sets], dtype=np.int64)
    def K_space(B):                       # K_L for the basis B of L, one row per monomial in X_0..X_k
        D = q @ minors(B, Q, k+1) % P
        X = [(-1)**i * (p @ minors(np.delete(B, i, 0), I, k) % P) % P for i in range(k+1)]
        out = []
        for mon in itertools.combinations_with_replacement(range(k+1), m):
            f = powm(D, d)
            for i in mon: f = f * X[i] % P
            out.append(f)
        return np.array(out)
    def forms(X, cnt): return X @ rng.integers(0, P, (X.shape[1], cnt)) % P
    cnt = 200
    while True:
        p, q = data(frames(kind, n, k, cnt, rng))
        B = (powm(forms(p, cnt+20), m) * powm(forms(q, cnt+20), d) % P).T
        R, piv = rref(B)
        if len(piv) < cnt - 10: break
        cnt *= 2
    N = len(piv); p, q = p[piv], q[piv]
    def ann_S(a):
        if REVERSE: a = a[::-1]
        z = contract(q, a); L = rng.integers(0, P, (len(I), N+20))
        return ann((powm(p @ L % P, m) * powm(z @ L % P, d) % P).T)
    res = {}
    for name, labs in labelsets(n, k, rng):
        St = np.zeros((0, N), dtype=np.int64); seq = []
        for a in labs:
            St = np.vstack([St, ann_S(a)]); St, _ = rref(St); seq.append(N - len(St))
            B, _ = rref(np.array(labs[:len(seq)]))
            if len(B) == k+1:             # K_L lies in every S_a of the list and has dimension binom(m+k, k)
                K = K_space(B); assert (St @ K.T % P == 0).all(), ('K_L not contained', name)
                assert len(rref(K)[1]) == comb(m+k, k), ('dim K_L', name)
        res[name] = seq
    return N, res
