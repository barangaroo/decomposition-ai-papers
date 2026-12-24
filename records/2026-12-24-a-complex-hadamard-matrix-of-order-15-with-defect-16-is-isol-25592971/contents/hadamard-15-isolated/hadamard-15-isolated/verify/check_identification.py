"""Proposition 9 (identification) and a calibration of the cubic obstruction against a published value.

  [P1] Line graph of the Petersen graph (vertices: the 15 edges of the Petersen graph on the 2-subsets of {0..4},
       adjacency: sharing an endpoint): A1 its adjacency matrix, A2 = A1^2 - A1 - 4I, A3 = J - I - A1 - A2 (the distance-1,2,3
       matrices; the formula for A2 is the one in the Magma code of Ikuta-Munemasa, arXiv:1411.0057v3, appendix).
       For x = z = (5 + s sqrt(-11))/6, y = -1 (s = +1 and s = -1), I + x A1 + y A2 + z A3 is a complex Hadamard matrix,
       and an explicit relabelling of the 15 vertices turns it into H (s = +1) or the complex conjugate of H (s = -1).
  [P2] Calibration: for the order-13 Butson matrix and the tangent R printed in Hall-Nicoara (arXiv:2611.20136v2,
       (4.1)-(4.2)), the same cubic routine as in check_matrix.py gives H H* = 13 I, dephased defect 1 with tangent R,
       Tr(((R o H)H*)^3) = -538434, sum R_ij^3 = -3018 and O_H(R) = -168/169, the values of their Proposition 4.1.
"""
from common import *   # noqa: F401,F403  (also refuses python -O)
import itertools, time

t0 = time.time()
H = matrix_H()
K = F11

# [P1]
pv = list(itertools.combinations(range(5), 2))
edges = [(a, b) for a in range(10) for b in range(a + 1, 10) if not set(pv[a]) & set(pv[b])]
assert len(edges) == 15
A1 = [[1 if i != j and set(edges[i]) & set(edges[j]) else 0 for j in range(15)] for i in range(15)]
A1sq = [[sum(A1[i][k]*A1[k][j] for k in range(15)) for j in range(15)] for i in range(15)]
A2 = [[A1sq[i][j] - A1[i][j] - (4 if i == j else 0) for j in range(15)] for i in range(15)]
assert all(x in (0, 1) for r in A2 for x in r)
A3 = [[1 - (i == j) - A1[i][j] - A2[i][j] for j in range(15)] for i in range(15)]
assert all(x in (0, 1) for r in A3 for x in r) and all(sum(r) == 2 for r in A3)
# relabelling: find phi with A2[phi e][phi f] = [|e & f| = 1] (distance-2 graph = triangular graph T(6))
T = [[1 if len(set(PAIRS[i]) & set(PAIRS[j])) == 1 else 0 for j in range(15)] for i in range(15)]


def find_iso(G1, G2):
    n = len(G1)
    phi = [-1]*n
    used = [False]*n

    def ok(i, v):
        return all(G1[i][j] == G2[v][phi[j]] for j in range(i))

    def bt(i):
        if i == n:
            return True
        for v in range(n):
            if not used[v] and ok(i, v):
                phi[i] = v; used[v] = True
                if bt(i + 1):
                    return True
                used[v] = False
        return False
    assert bt(0)
    return phi


phi = find_iso(T, A2)     # T[e][f] = A2[phi e][phi f]
for sgn in (1, -1):
    x = (Fr(5, 6), Fr(sgn, 6))
    M = [[K.one if i == j else (x if (A1[i][j] or A3[i][j]) else (Fr(-1), Fr(0))) for j in range(15)] for i in range(15)]
    assert is_hadamard(M, K)
    target = H if sgn == 1 else [[K.conj(v) for v in r] for r in H]
    assert all(M[phi[e]][phi[f]] == target[e][f] for e in range(15) for f in range(15))
print("[P1] I + x A1 - A2 + x A3 (Petersen line graph, x = (5 +- sqrt(-11))/6) is Hadamard and is a relabelling of H and of its conjugate")

# [P2]
E13 = [[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,2,2,2,3,3,4,4,4],[0,0,0,1,3,4,4,5,1,4,2,2,3],[0,0,2,4,4,1,3,4,3,0,1,5,2],
       [0,0,3,3,2,0,2,5,5,2,4,2,5],[0,2,3,0,3,5,0,3,1,2,5,5,3],[0,2,5,3,5,4,2,2,5,0,0,2,3],[0,2,5,4,1,0,5,3,3,4,3,1,1],
       [0,3,1,3,5,3,1,5,0,3,3,5,1],[0,3,4,0,2,4,2,0,3,0,2,4,0],[0,4,1,4,3,3,5,1,3,2,0,1,5],[0,4,3,1,5,2,4,3,1,0,4,2,0],
       [0,4,3,2,1,1,5,1,5,4,1,4,3]]
R13 = [[0]*13,[0,-2,-1,-1,-1,2,-4,-1,-4,2,2,-4,-1],[0,-1,-2,1,-2,1,-2,-2,-4,-1,1,-2,-2],[0,-1,1,4,1,1,-2,1,-4,-1,1,-2,1],
       [0,-1,-2,1,-2,1,-2,-2,-4,-1,1,-2,-2],[0,-1,-2,-2,-2,-2,-2,-2,-4,-1,-2,-2,-2],[0,-1,-2,1,-2,1,-2,-2,-4,-1,1,-2,-2],
       [0,-1,-2,-2,-2,1,-5,-2,-4,-1,1,-5,-2],[0,-4,-4,-4,-4,-4,-4,-4,-8,-4,-4,-4,-4],[0,2,-1,-1,-1,2,-4,-1,-4,-2,2,-4,-1],
       [0,-1,-2,-2,-2,1,-5,-2,-4,-1,1,-5,-2],[0,-1,-2,1,-2,1,-2,-2,-4,-1,1,-2,-2],[0,-1,-2,-2,-2,-2,-2,-2,-4,-1,-2,-2,-2]]
K3 = Field(3)
om = (Fr(1, 2), Fr(1, 2))                 # exp(i pi/3) = (1 + sqrt(-3))/2
pw = [K3.one]
for _ in range(5):
    pw.append(K3.mul(pw[-1], om))
H13 = [[pw[e] for e in row] for row in E13]
assert is_hadamard(H13, K3)
L13 = linearised_rows(H13, K3)
deph = []
for j in range(13):
    r = [Fr(0)]*169; r[j] = Fr(1); deph.append(r)
for i in range(1, 13):
    r = [Fr(0)]*169; r[i*13] = Fr(1); deph.append(r)
ns = nullspace(L13 + deph, 169)
assert len(ns) == 1
v = [Fr(R13[i][j]) for i in range(13) for j in range(13)]
assert rank([ns[0], v]) == 1
h13 = h_matrix(R13, H13, K3)
A = [[(13*x[0], 13*x[1]) for x in r] for r in h13]        # A = (R o H) H^*
trA3 = retrace(cmatmul(A, A, K3), A, K3)
cube = sum(x**3 for r in R13 for x in r)
O13 = retrace(cmatmul(h13, h13, K3), h13, K3)/13 - Fr(cube, 169)
assert (trA3, cube, O13) == (-538434, -3018, Fr(-168, 169)), (trA3, cube, O13)
print(f"[P2] calibration on the order-13 example: defect 1, Tr(A^3) = {trA3}, sum R^3 = {cube}, O_H(R) = {O13}")
print(f"identification and calibration passed ({time.time()-t0:.1f}s)")
