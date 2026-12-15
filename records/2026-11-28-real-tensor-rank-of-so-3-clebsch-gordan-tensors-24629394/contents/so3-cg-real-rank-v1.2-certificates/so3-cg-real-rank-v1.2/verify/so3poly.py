"""My own exact model of real SO(3) irreps: A_l = R[x,y,z]_l / (x^2+y^2+z^2), basis = monomials
x^a y^b z^c with a<=1 (dimension 2l+1).  so(3) acts by L_x=y dz - z dy, L_y=z dx - x dz, L_z=x dy - y dx
(these kill r^2, so act on the quotient).  Everything in Fractions.  Standard library only."""
from fractions import Fraction as F
from itertools import combinations

def reduce(p):
    """normal form mod x^2+y^2+z^2 : rewrite x^2 -> -(y^2+z^2)"""
    out = {}
    stack = list(p.items())
    while stack:
        (a, b, c), v = stack.pop()
        if v == 0: continue
        if a >= 2:
            stack.append(((a - 2, b + 2, c), -v)); stack.append(((a - 2, b, c + 2), -v))
        else:
            out[(a, b, c)] = out.get((a, b, c), 0) + v
    return {k: v for k, v in out.items() if v != 0}

def basis(l):
    return [(a, b, l - a - b) for a in (0, 1) for b in range(l - a + 1)]

def mul(p, q):
    out = {}
    for (a, b, c), v in p.items():
        for (d, e, f), w in q.items():
            k = (a + d, b + e, c + f); out[k] = out.get(k, 0) + v * w
    return out

def diff(p, var):
    out = {}
    for m, v in p.items():
        if m[var] == 0: continue
        k = list(m); k[var] -= 1; k = tuple(k); out[k] = out.get(k, 0) + v * m[var]
    return out

def add(*ps):
    out = {}
    for s, p in ps:
        for k, v in p.items(): out[k] = out.get(k, 0) + s * v
    return {k: v for k, v in out.items() if v != 0}

X, Y, Z = {(1, 0, 0): F(1)}, {(0, 1, 0): F(1)}, {(0, 0, 1): F(1)}
def Lop(axis, p):
    if axis == 0: return add((1, mul(Y, diff(p, 2))), (-1, mul(Z, diff(p, 1))))
    if axis == 1: return add((1, mul(Z, diff(p, 0))), (-1, mul(X, diff(p, 2))))
    return add((1, mul(X, diff(p, 1))), (-1, mul(Y, diff(p, 0))))

def coords(p, l):
    p = reduce(p); B = basis(l); idx = {m: i for i, m in enumerate(B)}
    v = [F(0)] * len(B)
    for m, c in p.items(): v[idx[m]] += c
    return v

def Lmat(axis, l):
    B = basis(l); cols = [coords(Lop(axis, {m: F(1)}), l) for m in B]
    return [[cols[j][i] for j in range(len(B))] for i in range(len(B))]

def stretched(l1, l2):
    d = l1 + l2; B1, B2 = basis(l1), basis(l2)
    return [[coords(mul({m1: F(1)}, {m2: F(1)}), d) for m2 in B2] for m1 in B1]

def bracket(l1, l2):
    """(f,g) -> det[(x,y,z), grad f, grad g] mod r^2 : an so(3)-equivariant map A_l1 x A_l2 -> A_{l1+l2-1}"""
    d = l1 + l2 - 1; B1, B2 = basis(l1), basis(l2); T = []
    for m1 in B1:
        row = []
        f = {m1: F(1)}; gf = [diff(f, i) for i in range(3)]
        for m2 in B2:
            g = {m2: F(1)}; gg = [diff(g, i) for i in range(3)]
            cr = [add((1, mul(gf[1], gg[2])), (-1, mul(gf[2], gg[1]))), add((1, mul(gf[2], gg[0])), (-1, mul(gf[0], gg[2]))),
                  add((1, mul(gf[0], gg[1])), (-1, mul(gf[1], gg[0])))]
            row.append(coords(add((1, mul(X, cr[0])), (1, mul(Y, cr[1])), (1, mul(Z, cr[2]))), d))
        T.append(row)
    return T

def action(l):
    """(a, f) -> L_a f : the (1,l->l) channel"""
    B = basis(l)
    return [[coords(Lop(ax, {m: F(1)}), l) for m in B] for ax in range(3)]

def check_equivariant(T, l1, l2, l3):
    """sum_i L1[i',i]T[i,j,k] + L2..  = L3 applied : i.e. L3 T(f,g) = T(L1 f, g) + T(f, L2 g)"""
    n1, n2, n3 = 2*l1+1, 2*l2+1, 2*l3+1
    for ax in range(3):
        A, Bm, C = Lmat(ax, l1), Lmat(ax, l2), Lmat(ax, l3)
        for i in range(n1):
            for j in range(n2):
                lhs = [sum(C[k][kk] * T[i][j][kk] for kk in range(n3)) for k in range(n3)]
                rhs = [sum(A[ii][i] * T[ii][j][k] for ii in range(n1)) + sum(Bm[jj][j] * T[i][jj][k] for jj in range(n2)) for k in range(n3)]
                if lhs != rhs: return False
    return True

def nonzero(T):
    return any(v != 0 for a in T for b in a for v in b)

def rank(M):
    M = [row[:] for row in M]; r = 0; nr = len(M); nc = len(M[0]) if M else 0
    for c in range(nc):
        p = next((i for i in range(r, nr) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; pv = M[r][c]
        for i in range(nr):
            if i != r and M[i][c] != 0:
                f = M[i][c] / pv; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def nullspace(M, ncols):
    M = [row[:] for row in M]; pivots = []; r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; pv = M[r][c]; M[r] = [a / pv for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c); r += 1
    free = [c for c in range(ncols) if c not in pivots]; basisv = []
    for fc in free:
        v = [F(0)] * ncols; v[fc] = F(1)
        for i, pc in enumerate(pivots): v[pc] = -M[i][fc]
        basisv.append(v)
    return basisv

def ldl_signs(Q):
    """exact symmetric Gaussian elimination; returns list of pivots (None if a zero pivot hit)"""
    n = len(Q); A = [row[:] for row in Q]; piv = []
    for k in range(n):
        if A[k][k] == 0: return None
        piv.append(A[k][k])
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n): A[i][j] -= f * A[k][j]
    return piv
