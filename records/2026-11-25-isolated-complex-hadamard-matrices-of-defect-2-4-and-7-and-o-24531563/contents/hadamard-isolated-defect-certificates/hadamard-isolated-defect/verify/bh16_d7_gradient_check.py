"""BH(16,4) line 1771119 (project claim d=7): exact defect + exact cubic; Macaulay full-rank test (mod p, numpy int64 exact)
for 'grad O_H has no nonzero complex zero'.  If that fails, the real-only claim would need the project's SOS cert."""
import sys, os, io, zipfile, itertools
import numpy as np
from fractions import Fraction as F
from math import lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qf import nullspace_Q
import bh12_exact as B
import json
L = json.load(open(B.DATA))['BH-16-4:1771119'].encode()
n, q = 16, 4
assert L[:2] == b'BH' and L[3] - 48 == n and L[5] - 48 == q
s = L[6:]
E = [[s[i * n + j] - 48 for j in range(n)] for i in range(n)]
H = [[B.omega_pow(q, E[i][j]) for j in range(n)] for i in range(n)]
G = B.mm(H, B.adj(H))
had = all(G[i][j] == ((F(n), F(0), F(0), F(0)) if i == j else (F(0),) * 4) for i in range(n) for j in range(n))
idx = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(1, n) for j in range(1, n))}
rows = []
for i in range(n):
    for k in range(i + 1, n):
        re = [F(0)] * len(idx); im = [F(0)] * len(idx)
        for j in range(n):
            c = B.mul(H[i][j], B.conj(H[k][j]))
            for (r, sg) in (((i, j), 1), ((k, j), -1)):
                if r in idx: re[idx[r]] += sg * c[0]; im[idx[r]] += sg * c[1]
        rows += [re, im]
rk, basis = nullspace_Q(rows, len(idx))
d = len(basis)
print(f'BH(16,4) line 1771119: Hadamard={had}, defect={d}', flush=True)
Rs = []
for v in basis:
    Lc = 1
    for x in v: Lc = lcm(Lc, x.denominator)
    R = [[F(0)] * n for _ in range(n)]
    for (i, j), t in idx.items(): R[i][j] = v[t] * Lc
    Rs.append(R)
hs = [B.hR(R, H) for R in Rs]
T = {}
for a, b, c in itertools.combinations_with_replacement(range(d), 3):
    t3 = B.scal(F(1, n), B.tr(B.mm(B.mm(hs[a], hs[b]), hs[c])))
    T[(a, b, c)] = t3[0] - sum(Rs[a][i][j] * Rs[b][i][j] * Rs[c][i][j] for i in range(n) for j in range(n)) / n**2
g = []
for a in range(d):
    poly = {}
    for b in range(d):
        for c in range(d):
            e = [0] * d; e[b] += 1; e[c] += 1
            poly[tuple(e)] = poly.get(tuple(e), 0) + 3 * T[tuple(sorted((a, b, c)))]
    Lc = 1
    for x in poly.values(): Lc = lcm(Lc, F(x).denominator)
    g.append({k: int(v * Lc) for k, v in poly.items() if v})
p = 32003
for D in range(3, d + 2):
    mons = [e for e in itertools.product(range(D + 1), repeat=d) if sum(e) == D]
    col = {m: i for i, m in enumerate(mons)}
    mult = [e for e in itertools.product(range(D - 1), repeat=d) if sum(e) == D - 2]
    M = np.zeros((len(g) * len(mult), len(mons)), dtype=np.int64)
    r = 0
    for ga in g:
        for m in mult:
            for e, cf in ga.items():
                M[r, col[tuple(x + y for x, y in zip(e, m))]] += cf
            r += 1
    M %= p
    rank = 0
    for c in range(M.shape[1]):
        nz = np.nonzero(M[rank:, c])[0]
        if len(nz) == 0: continue
        piv = rank + nz[0]
        M[[rank, piv]] = M[[piv, rank]]
        M[rank] = (M[rank] * pow(int(M[rank, c]), p - 2, p)) % p
        f = M[:, c].copy(); f[rank] = 0
        M -= (f[:, None] * M[rank][None, :]) % p
        M %= p
        rank += 1
        if rank == M.shape[0]: break
    print(f'  degree {D}: rank(ideal_D) mod {p} = {rank} / {len(mons)} monomials', flush=True)
