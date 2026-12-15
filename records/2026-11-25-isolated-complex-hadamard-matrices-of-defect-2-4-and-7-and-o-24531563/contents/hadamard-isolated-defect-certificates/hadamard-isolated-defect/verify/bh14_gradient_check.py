"""BH(14,4) lines 647 (claimed d=2) and 656 (claimed d=4): exact defect, exact cubic O_H on dephased T_H,
and an exact proof that grad O_H has no nonzero COMPLEX zero: all monomials of degree 2d-1+... are shown to lie in
the ideal of the d quadratics (Macaulay matrix full rank mod p => full rank over Q => ideal m-primary)."""
import sys, os, itertools
from fractions import Fraction as F
from math import gcd, lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qf import nullspace_Q, rank_mod_p
from bh12_exact import load, omega_pow, mul, conj, mm, adj, hR, tr, scal

def run(n, q, line):
    E = load(n, q, line)
    H = [[omega_pow(q, E[i][j]) for j in range(n)] for i in range(n)]
    G = mm(H, adj(H))
    had = all(G[i][j] == ((F(n), F(0), F(0), F(0)) if i == j else (F(0),) * 4) for i in range(n) for j in range(n))
    idx = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(1, n) for j in range(1, n))}
    rows = []
    for i in range(n):
        for k in range(i + 1, n):
            re = [F(0)] * len(idx); im = [F(0)] * len(idx)
            for j in range(n):
                c = mul(H[i][j], conj(H[k][j]))
                for (r, sg) in (((i, j), 1), ((k, j), -1)):
                    if r in idx:
                        re[idx[r]] += sg * c[0]; im[idx[r]] += sg * c[1]
            rows += [re, im]
    rk, basis = nullspace_Q(rows, len(idx))
    d = len(basis)
    Rs = []
    for v in basis:
        Lc = 1
        for x in v: Lc = lcm(Lc, x.denominator)
        R = [[F(0)] * n for _ in range(n)]
        for (i, j), t in idx.items(): R[i][j] = v[t] * Lc
        Rs.append(R)
    hs = [hR(R, H) for R in Rs]
    T = {}
    for a, b, c in itertools.combinations_with_replacement(range(d), 3):
        t3 = scal(F(1, n), tr(mm(mm(hs[a], hs[b]), hs[c])))
        T[(a, b, c)] = t3[0] - sum(Rs[a][i][j] * Rs[b][i][j] * Rs[c][i][j] for i in range(n) for j in range(n)) / n**2
    # gradient quadratics g_a = dO/dx_a as dict monomial(exponent tuple)->coef
    def sym(a, b, c): return T[tuple(sorted((a, b, c)))]
    g = []
    for a in range(d):
        poly = {}
        for b in range(d):
            for c in range(d):
                e = [0] * d; e[b] += 1; e[c] += 1
                poly[tuple(e)] = poly.get(tuple(e), 0) + 3 * sym(a, b, c)
        Lc = 1
        for x in poly.values(): Lc = lcm(Lc, F(x).denominator)
        g.append({k: int(v * Lc) for k, v in poly.items() if v})
    # Macaulay test in degree D = d+1 (socle degree of a regular sequence of d quadratics is d)
    D = d + 1
    mons = [e for e in itertools.product(range(D + 1), repeat=d) if sum(e) == D]
    col = {m: i for i, m in enumerate(mons)}
    mult = [e for e in itertools.product(range(D - 1), repeat=d) if sum(e) == D - 2]
    M = []
    for ga in g:
        for m in mult:
            row = [0] * len(mons)
            for e, cf in ga.items():
                row[col[tuple(x + y for x, y in zip(e, m))]] += cf
            M.append(row)
    p = 1000003
    r = rank_mod_p(M, len(mons), p)
    print(f'BH({n},{q}) line {line}: Hadamard={had} defect={d}; cubic coeffs (a<=b<=c)={ {k: str(v) for k, v in T.items()} if d<=2 else "(d=%d, omitted)" % d }')
    print(f'   Macaulay matrix degree {D}: rank mod {p} = {r} / {len(mons)} monomials -> '
          f'{"ALL degree-%d monomials in ideal => grad O_H has no nonzero complex zero => isolated" % D if r == len(mons) else "not full"}')

if __name__ == '__main__':
    run(14, 4, 647)
    run(14, 4, 656)
