"""Stress tests: try to break the result. Every check asserts. Run after check_matrix.py and check_identity.py.

Independent recomputation
  [S1] rho is a homomorphism: rho(s) rho(t) = rho(st) for all 720 x 720 pairs (NumPy integers).
  [S2] Molien dimensions by a second route (Newton's identities on traces of powers instead of characteristic
       polynomials): dim of invariant forms of degree 2, 3, 8 on V are 1, 2, 720.
  [S3] unisolvence again with a different seed and a different prime.
  [S4] the exact solution of the 720 x 720 system, recomputed here, makes the Gram blocks positive definite also
       by LDL^T in reversed index order.
  [S5] the identity is a polynomial identity, not only an interpolation: at 3 fresh points outside the sample set
       (evaluated by the NumPy program), P vanishes exactly.
Boundary and excluded cases
  [S6] the other Petersen line-graph matrices: (x,y,z) = (1, (-7+sqrt(-15))/8, 1) has defect 0 and
       ((-1+sqrt(-15))/4, its inverse, 1) has defect 10 (catalogue values), so the stored basis cannot be a basis of
       their tangent slices; the complex conjugate of H has defect 16.
Mutations (each must be rejected)
  [M1] one basis entry changed by 1 -> no longer in V;  [M2] one entry of the cubic tensor changed -> not invariant;
  [M3] one sample point replaced by a copy of another -> rank < 720;  [M4] one fixed Gram diagonal entry negated ->
  not positive definite;  [M5] sign of the (x^T G0 x)^4 term flipped -> the solved Gram blocks are not positive
  definite;  [M6] one solved multiplier perturbed by 10^-30 -> P no longer vanishes at a fresh point.
"""
from common import *   # noqa: F401,F403  (also refuses python -O)
import random, time
import numpy as np
import flint
from evalnp import Evaluator

t0 = time.time()
cert = load_certificate()
st = json.load(open(os.path.join(OUT, "structure.json")))
rho = st["rho"]
R = np.array(rho, dtype=np.int64)
rejected = 0

# [S1]
comp = {s: i for i, s in enumerate(PERMS)}
for i, s in enumerate(PERMS):
    prod = np.einsum("ij,tjk->tik", R[i], R)
    idx = [comp[tuple(s[t[k]] for k in range(6))] for t in PERMS]
    assert np.array_equal(prod, R[idx])
print("[S1] rho(s) rho(t) = rho(st) for all 518400 pairs")

# [S2]
def molien_newton(deg):
    tot = Fr(0)
    for r in R:
        p = [None] + [int(np.trace(np.linalg.matrix_power(r, m))) for m in range(1, deg + 1)]
        h = [Fr(1)] + [Fr(0)]*deg
        for k in range(1, deg + 1):
            h[k] = sum(h[k - m]*p[m] for m in range(1, k + 1))/k
        tot += h[deg]
    return tot/720
dims = {k: molien_newton(k) for k in (2, 3, 8)}
assert dims == {2: 1, 3: 2, 8: 720}, dims
print(f"[S2] Molien by power sums: invariant forms of degree 2, 3, 8 have dimensions {dims[2]}, {dims[3]}, {dims[8]}")

# [S3]
def eval_matrix(points, seed, q):
    rng = random.Random(seed)
    V = np.array([[rng.randint(-4, 4) for _ in range(16)] for _ in range(720)], dtype=np.int64)
    P = np.array(points, dtype=np.int64)
    E = np.zeros((len(points), 720), dtype=np.int64)
    for s in range(len(points)):
        L = ((R @ P[s]) @ V.T) % q
        L2 = (L*L) % q; L4 = (L2*L2) % q; L8 = (L4*L4) % q
        E[s] = L8.sum(axis=0) % q
    return flint.nmod_mat(E.tolist(), q).rank()
q2 = 2147483587
assert flint.fmpz(q2).is_prime()
assert eval_matrix(cert["points"], 777, q2) == 720
print(f"[S3] unisolvence with another seed and the prime {q2}: rank 720")
pts_bad = [list(p) for p in cert["points"]]; pts_bad[1] = list(pts_bad[0])
assert eval_matrix(pts_bad, 777, q2) < 720
rejected += 1
print("[M3] a duplicated sample point is rejected (rank < 720)")

# exact system from the C++ output (already cross-checked by recompute_identity.py)
rows = sorted((l.split() for l in open(os.path.join(OUT, "eval_out.txt")).read().strip().split("\n")), key=lambda x: int(x[0]))
NW, NPIV = len(cert["W"]), len(cert["free_positions"])
Df, DB = cert["D_f"], cert["D_B"]
sizes = cert["block_sizes"]
tri = [(b, r_, c_) for b, m in enumerate(sizes) for c_ in range(m) for r_ in range(c_ + 1)]
free = cert["free_positions"]
mult = [1 if tri[t][1] == tri[t][2] else 2 for t in free]


def solve(sign):
    A = flint.fmpz_mat(720, NW + NPIV); b = flint.fmpz_mat(720, 1)
    for s, x in enumerate(rows):
        for j in range(NW):
            A[s, j] = Df*Df*DB*int(x[2 + j])
        for k in range(NPIV):
            A[s, NW + k] = -DB*mult[k]*int(x[2 + NW + k])
        b[s, 0] = sign*Df*Df*DB*720*int(x[1])**4 + int(x[-1])
    X = flint.fmpq_mat(A).solve(flint.fmpq_mat(b))
    return [X[j, 0] for j in range(NW)], [X[NW + k, 0] for k in range(NPIV)]


def blocks(beta, override=None):
    val = [flint.fmpq(v, DB) for v in cert["B_round_num"]]
    for k, t in enumerate(free):
        val[t] = beta[k]
    if override:
        for t, v in override.items():
            val[t] = v
    out, off = [], 0
    for m in sizes:
        M = [[None]*m for _ in range(m)]
        for t in range(off, off + m*(m + 1)//2):
            _, i, j = tri[t]
            M[i][j] = M[j][i] = val[t]
        off += m*(m + 1)//2
        out.append(M)
    return out, val


def posdef(M, reverse=False):
    m = len(M)
    order = list(range(m))[::-1] if reverse else list(range(m))
    A = [[M[order[i]][order[j]] for j in range(m)] for i in range(m)]
    for k in range(m):
        if not A[k][k] > 0:
            return False
        inv = 1/A[k][k]
        for i in range(k + 1, m):
            f = A[i][k]*inv
            if f != 0:
                for j in range(k + 1, m):
                    A[i][j] -= f*A[k][j]
    return True


c, beta = solve(1)
blk, val = blocks(beta)
assert all(posdef(M, reverse=True) for M in blk)
print("[S4] exact solution recomputed; all 11 Gram blocks positive definite by reversed-order LDL^T")

# [M4]
t_diag = next(t for t in range(len(tri)) if tri[t][0] == 0 and tri[t][1] == tri[t][2] and t not in free)
blk_bad, _ = blocks(beta, {t_diag: -flint.fmpq(cert["B_round_num"][t_diag], DB)})
assert not posdef(blk_bad[0])
rejected += 1
print("[M4] a negated Gram diagonal entry is rejected (block not positive definite)")

# [M5]
c_bad, beta_bad = solve(-1)
blk_bad, _ = blocks(beta_bad)
assert not all(posdef(M) for M in blk_bad)
rejected += 1
print("[M5] with the sign of the (x^T G0 x)^4 term flipped, the solved Gram blocks are not positive definite")

# [S5] fresh points
ev = Evaluator(cert, st, load_U())
rng = random.Random(4242)
sample = {tuple(p) for p in cert["points"]}


def P_at(p, cvec):
    n2, Id, G = ev.evaluate(p)
    s_id = sum(cvec[j]*Id[j] for j in range(NW))
    s_gram = sum((1 if tri[t][1] == tri[t][2] else 2)*val[t]*G[t] for t in range(len(tri)))
    return s_id - 720*n2**4 - s_gram/(Df*Df)


fresh = []
while len(fresh) < 3:
    p = tuple(rng.randint(-1, 1) for _ in range(16))
    if p not in sample and any(p):
        fresh.append(p)
for p in fresh:
    assert P_at(p, c) == 0
print("[S5] P vanishes exactly at 3 fresh points outside the sample set (polynomial identity confirmed)")

# [M6]
c_pert = list(c); c_pert[0] += flint.fmpq(1, 10**30)
assert P_at(fresh[0], c_pert) != 0
rejected += 1
print("[M6] a multiplier perturbed by 10^-30 is rejected (P nonzero at a fresh point)")

# [M1]
H = matrix_H()
Lrows = linearised_rows(H, F11) + slice_rows(N)
Bm = [[row[:] for row in Rm] for Rm in cert["basis"]]
Bm[3][2][7] += 1
v = [Fr(Bm[3][i][j]) for i in range(N) for j in range(N)]
assert any(sum(a*b for a, b in zip(row, v)) != 0 for row in Lrows)
rejected += 1
print("[M1] a basis matrix with one entry changed is rejected (not in V)")

# [M2]
T3 = [[[x for x in r] for r in p] for p in st["T3"]]
T3[0][1][2] += 1; T3[0][2][1] += 1; T3[1][0][2] += 1; T3[1][2][0] += 1; T3[2][0][1] += 1; T3[2][1][0] += 1
Tn = np.array(T3, dtype=np.int64)
gen = comp[(1, 2, 3, 4, 5, 0)]
r = R[gen]
assert not np.array_equal(np.einsum("ijk,ia,jb,kc->abc", Tn, r, r, r), Tn)
assert np.array_equal(np.einsum("ijk,ia,jb,kc->abc", np.array(st["T3"]), r, r, r), np.array(st["T3"]))
rejected += 1
print("[M2] a cubic tensor with one changed coefficient is rejected (not S6-invariant)")

# [S6]
def defect(Hm, K):
    L = linearised_rows(Hm, K)
    n = len(Hm)
    return n*n - rank(L) - (2*n - 1)
pv = __import__("itertools").combinations(range(5), 2)
pv = list(pv)
edges = [(a, b) for a in range(10) for b in range(a + 1, 10) if not set(pv[a]) & set(pv[b])]
A1 = [[1 if i != j and set(edges[i]) & set(edges[j]) else 0 for j in range(15)] for i in range(15)]
A1sq = [[sum(A1[i][k]*A1[k][j] for k in range(15)) for j in range(15)] for i in range(15)]
A2 = [[A1sq[i][j] - A1[i][j] - (4 if i == j else 0) for j in range(15)] for i in range(15)]
K15 = Field(15)


def petersen(x, y, z, K):
    return [[K.one if i == j else (x if A1[i][j] else (y if A2[i][j] else z)) for j in range(15)] for i in range(15)]


y39 = (Fr(-7, 8), Fr(1, 8))
H39 = petersen(K15.one, y39, K15.one, K15)
assert is_hadamard(H39, K15)
x41 = (Fr(-1, 4), Fr(1, 4)); x41inv = K15.conj(x41)
H41 = petersen(x41, x41inv, K15.one, K15)
assert is_hadamard(H41, K15)
d39, d41 = defect(H39, K15), defect(H41, K15)
assert (d39, d41) == (0, 10), (d39, d41)
Hc = [[F11.conj(v) for v in r] for r in H]
assert defect(Hc, F11) == 16
print(f"[S6] other Petersen line-graph matrices: defects {d39} and {d41}; conjugate of H: defect 16")

assert rejected == 6
print(f"stress: all {rejected} mutations rejected, all recomputations agree ({time.time()-t0:.1f}s)")
