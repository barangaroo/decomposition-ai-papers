"""Computational result 5: the matrix, its defect, the slice V, the S6 action and the cubic obstruction.

Checks (all exact):
  [1] |H_ij| = 1 and H H* = 15 I.
  [2] the real solution space K of the linearised equations h_R = h_R^* has dimension 45; with the 30 row/column-sum
      conditions it drops to dim V = 16, so the dephased defect is d(H) = 45 - 29 = 16.
  [3] the 16 stored integer matrices lie in V and are linearly independent (a basis of V).
  [4] for every sigma in S6, the map R -> sigma.R, (sigma.R)[sigma e][sigma f] = R[e][f], maps V to V; its matrix rho(sigma)
      in the stored basis is integral (all 720 matrices, checked on all 225 entries).
  [5] the Frobenius Gram matrix G0 of the basis is positive definite and rho(sigma)^T G0 rho(sigma) = G0.
  [6] the cubic O(x) = tau(h_x^3) - (1/225) sum_ij x_ij^3 on V, x = sum_a x_a R_a, has a symmetric coefficient tensor C;
      T3 = kappa*C is a primitive integer tensor with kappa > 0.
  [7] O(rho(sigma) x) = O(x) for all 720 sigma.
Writes out/structure.json (rho, G0, T3) for the other verifiers.
"""
from common import *   # noqa: F401,F403  (also refuses python -O)
import math, time

t0 = time.time()
H = matrix_H()
K = F11
assert is_hadamard(H, K)
print("[1] |H_ij| = 1 and H H* = 15 I, exactly in Q(sqrt(-11))")

L = linearised_rows(H, K)
S = slice_rows(N)
dimK = N*N - rank(L)
dimV = N*N - rank(L + S)
assert (dimK, dimV) == (45, 16), (dimK, dimV)
print(f"[2] dim K = {dimK} = 29 (row and column phases) + {dimV}; dephased defect d(H) = {dimV}")

cert = load_certificate()
B = cert["basis"]
assert len(B) == 16 and all(len(R) == N and all(len(r) == N for r in R) for R in B)
flat = [[R[i][j] for i in range(N) for j in range(N)] for R in B]
for v in flat:
    for row in L + S:
        assert sum(a*b for a, b in zip(row, v)) == 0
assert rank([[Fr(x) for x in v] for v in flat]) == 16
print("[3] the 16 stored integer matrices lie in V and form a basis of V")

pos = []
for e in range(N*N):
    if rank([[Fr(flat[a][p]) for a in range(16)] for p in pos + [e]]) == len(pos) + 1:
        pos.append(e)
    if len(pos) == 16:
        break
assert len(pos) == 16


def solve(M, rhs):
    m = len(M)
    A = [M[i][:] + [rhs[i]] for i in range(m)]
    for c in range(m):
        p = next(r for r in range(c, m) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x/pv for x in A[c]]
        for r in range(m):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    return [A[i][m] for i in range(m)]


Msub = [[Fr(flat[a][p]) for a in range(16)] for p in pos]
rho = []
for s in PERMS:
    pi = [PIDX[tuple(sorted((s[a], s[b])))] for (a, b) in PAIRS]
    inv = [0]*N
    for e, f in enumerate(pi):
        inv[f] = e
    cols = []
    for b in range(16):
        img = [B[b][inv[i]][inv[j]] for i in range(N) for j in range(N)]
        x = solve(Msub, [Fr(img[p]) for p in pos])
        for e in range(N*N):
            assert sum(x[a]*flat[a][e] for a in range(16)) == img[e]
        assert all(t.denominator == 1 for t in x)
        cols.append([int(t) for t in x])
    rho.append([[cols[b][a] for b in range(16)] for a in range(16)])
print("[4] S6 acts on V: all 720 matrices rho(sigma) are integral and reproduce the action on all 225 entries")


def mm(X, Y):
    return [[sum(X[i][k]*Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


G0 = [[sum(flat[a][e]*flat[b][e] for e in range(N*N)) for b in range(16)] for a in range(16)]
assert ldl_positive(G0)
for r in rho:
    assert mm(mm([list(c) for c in zip(*r)], G0), r) == G0
print("[5] the Frobenius Gram matrix G0 is positive definite and S6-invariant")

hs = [h_matrix(R, H, K) for R in B]
for h in hs:
    assert all(h[i][k] == K.conj(h[k][i]) for i in range(N) for k in range(N))
C = {}
for a in range(16):
    for b in range(a, 16):
        hab = cmatmul(hs[a], hs[b], K)
        for c in range(b, 16):
            cube = sum(B[a][i][j]*B[b][i][j]*B[c][i][j] for i in range(N) for j in range(N))
            C[(a, b, c)] = retrace(hab, hs[c], K)/N - Fr(cube, N*N)
den = 1
for v in C.values():
    den = math.lcm(den, v.denominator)
g = 0
for v in C.values():
    g = math.gcd(g, abs(int(v*den)))
kappa = Fr(den, g)
T3 = [[[None]*16 for _ in range(16)] for _ in range(16)]
for a in range(16):
    for b in range(16):
        for c in range(16):
            v = C[tuple(sorted((a, b, c)))]*kappa
            assert v.denominator == 1
            T3[a][b][c] = int(v)
assert kappa > 0
print(f"[6] cubic obstruction on V: T3 = {kappa} * C is a primitive integer symmetric tensor, max |T3| = {max(abs(x) for p in T3 for q in p for x in q)}")

for r in rho:
    X = [[[sum(T3[i][j][k]*r[k][c] for k in range(16)) for c in range(16)] for j in range(16)] for i in range(16)]
    Y = [[[sum(X[i][j][c]*r[j][b] for j in range(16)) for c in range(16)] for b in range(16)] for i in range(16)]
    Z = [[[sum(Y[i][b][c]*r[i][a] for i in range(16)) for c in range(16)] for b in range(16)] for a in range(16)]
    assert Z == T3
print("[7] O(rho(sigma) x) = O(x) for all 720 sigma")

json.dump({"rho": rho, "G0": G0, "T3": T3, "kappa": str(kappa)}, open(os.path.join(OUT, "structure.json"), "w"))
print(f"matrix checks passed: d(H) = 16, basis, S6 action and invariant cubic confirmed ({time.time()-t0:.1f}s)")
