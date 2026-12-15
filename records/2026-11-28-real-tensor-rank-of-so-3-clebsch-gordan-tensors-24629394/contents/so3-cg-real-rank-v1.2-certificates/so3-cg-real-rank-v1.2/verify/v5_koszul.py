"""Exact Koszul-flattening lower bounds on MY OWN models (so3poly.py):
 row 23: (1,l->l) channel (a,f) -> L_a f, p=1 flattening, l=1..8  -> border rank >= ceil(rank/2)
 row 32: (2,2->2) channel = polarised Tr(A^3) on traceless symmetric 3x3, p=2 flattening -> >= ceil(rank/6)"""
import os as _os
_DATA = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data")
import sys
from fractions import Fraction as F
from itertools import combinations
from math import comb, ceil
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from so3poly import *

def koszul(T, nA, nB, nC, p):
    """T[a][b][c]; T_A^{wedge p}: Lambda^p A (x) B* -> Lambda^{p+1} A (x) C,  (w x e_b) -> sum_a (e_a ^ w) x T[a][b][:]"""
    Sp = list(combinations(range(nA), p)); Sp1 = list(combinations(range(nA), p + 1)); idx1 = {s: i for i, s in enumerate(Sp1)}
    M = [[F(0)] * (len(Sp) * nB) for _ in range(len(Sp1) * nC)]
    for si, s in enumerate(Sp):
        for b in range(nB):
            col = si * nB + b
            for a in range(nA):
                if a in s: continue
                t = tuple(sorted((a,) + s)); sign = (-1) ** sum(1 for x in s if x < a)
                for c in range(nC):
                    v = T[a][b][c]
                    if v != 0: M[idx1[t] * nC + c][col] += sign * v
    return M

ok = True
for l in range(1, 9):
    T = action(l); T = [T[2], T[1], T[0]]; n = 2 * l + 1  # reorder axes (x,y,z) -> basis(1) order (z,y,x)
    assert check_equivariant(T, 1, l, l), "model not equivariant"
    r = rank(koszul(T, 3, n, n, 1)); lb = ceil(r / comb(2, 1))
    print(f"row23 (1,{l}->{l}) p=1 Koszul: size {3*n}x{3*n}, exact rank {r}, border-rank LB {lb}  (3l+2={3*l+2})")
    ok &= (lb == 3 * l + 2)

# (2,2->2): V_2 = traceless symmetric 3x3; basis
E = []
for (i, j) in ((0, 1), (0, 2), (1, 2)):
    M = [[F(0)] * 3 for _ in range(3)]; M[i][j] = M[j][i] = F(1); E.append(M)
E.append([[F(1), 0, 0], [0, F(-1), 0], [0, 0, F(0)]]); E.append([[F(0), 0, 0], [0, F(1), 0], [0, 0, F(-1)]])
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def tr(A): return A[0][0] + A[1][1] + A[2][2]
T = [[[tr(mm(mm(E[a], E[b]), E[c])) + tr(mm(mm(E[b], E[a]), E[c])) for c in range(5)] for b in range(5)] for a in range(5)]
sym = all(T[a][b][c] == T[b][c][a] == T[b][a][c] for a in range(5) for b in range(5) for c in range(5))
r = rank(koszul(T, 5, 5, 5, 2)); lb = ceil(r / comb(4, 2))
print(f"row32 (2,2->2) as polarised tr(A^3) on Sym^2_0(3): symmetric={sym}; p=2 Koszul 50x50 exact rank {r}, border-rank LB {lb}")
ok &= (lb == 8)
# same on the project's integer tensor for cross-check
import json
dd = json.load(open(_os.path.join(_DATA, "discovery", "tensors", "cg_2_2_2.json")))
T2 = [[[F(0)] * 5 for _ in range(5)] for _ in range(5)]
for i, j, k, v in dd["entries"]: T2[i][j][k] = F(v)
r2 = rank(koszul(T2, 5, 5, 5, 2)); print(f"   same flattening on project's cg_2_2_2.json: rank {r2}")
print("ALL KOSZUL CHECKS PASS" if ok else "KOSZUL CHECK FAILED")
