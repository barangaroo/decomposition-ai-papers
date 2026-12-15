#!/usr/bin/env python3
"""Independent exact checker (auditor-written, stdlib only) for 'sheared_fibration_gram_exact'
lattice-coloring certificates.  Run:  /usr/bin/python3 -I my_fib_check.py CERT.json [A11_ORBIT_RCOV2]

Claim proved if all checks pass:  chi(R^d, [1, ell]) <= k, by the Voronoi-cell coset coloring:
  colour of x := coset (v + S) where v is the (tie-broken) nearest point of L to x.
  * same cell: |x-y| <= diam V(L) <= 2 R_cov(L) <= D,   D^2 := 4 * sum_i R_cov(block_i)^2
    (block = Gram of successive orthogonal projections; nearest-plane argument).
  * different cells v, v+s (s in S\\0): |x-y| >= dist(s, V - V) = dist(s, 2V(L)).
    2V(L) = {x : <x,u> <= |u|^2  for all u in L}.  For w = sum lam_j u_j (lam>=0):
    every x in 2V has <x,w> <= sum lam_j |u_j|^2 =: c, hence dist(s,2V) >= (<s,w>-c)/|w|.
    Vectors with |s| > (1+ell) D automatically have dist(s,2V) >= |s| - D > ell D.
  If  min_s dist(s,2V) > ell * D  then scaling by c with c*D < 1 < c*ell... more precisely pick
  1/(minsep/ell) < c' ... the ratio > ell lets us scale so diam < 1 and separation > ell.
No code shared with the producer; own LDL, own enumeration, own block identification.
"""
import json, sys, time
from fractions import Fraction as F
from math import isqrt

def ldl(G):
    n = len(G); D = [F(0)]*n; L = [[F(0)]*n for _ in range(n)]
    for j in range(n):
        D[j] = G[j][j] - sum(L[j][k]**2 * D[k] for k in range(j))
        if D[j] <= 0: raise ValueError("not PD")
        L[j][j] = F(1)
        for i in range(j+1, n):
            L[i][j] = (G[i][j] - sum(L[i][k]*L[j][k]*D[k] for k in range(j))) / D[j]
    return L, D

def det(G):
    A = [[F(x) for x in r] for r in G]; n = len(A); s = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return F(0)
        if p != c: A[c], A[p] = A[p], A[c]; s = -s
        s *= A[c][c]
        for r in range(c+1, n):
            if A[r][c]:
                f = A[r][c]/A[c][c]; A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    return s

def inv(G):
    n = len(G); A = [[F(x) for x in G[i]] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x/pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]; A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]

def qf(G, x):
    n = len(x); return sum(G[i][j]*x[i]*x[j] for i in range(n) for j in range(n) if x[i] and x[j])

def floorF(q): return q.numerator // q.denominator
def ceilF(q): return -((-q.numerator) // q.denominator)

def enum(G, B):
    """All nonzero integer x with x^T G x <= B (exact).  Uses G = L D L^T with x^T G x =
    sum_j D_j (x_j + sum_{i>j} L[i][j] x_i)^2, enumerating x_{n-1} down to x_0."""
    L, D = ldl(G); n = len(G); out = []; x = [0]*n
    def rec(j, rem):
        c = sum(L[i][j]*x[i] for i in range(j+1, n))
        t = rem / D[j]                      # (x_j + c)^2 <= t
        r = isqrt(floorF(t)) + 1            # r > sqrt(t)
        for v in range(floorF(-c - r), ceilF(-c + r) + 1):
            e = D[j]*(v + c)**2
            if e <= rem:
                x[j] = v
                if j == 0:
                    if any(x): out.append(list(x))
                else: rec(j-1, rem - e)
        x[j] = 0
    rec(n-1, F(B)); return out

def schur(G, dims):
    """Return successive Schur-complement blocks: block i = Gram of projections of basis group i
    orthogonally to the span of groups 0..i-1 (ordering = column order of G)."""
    out = []; s = 0; n = len(G)
    for m in dims:
        # Schur complement of leading s x s in G restricted to [s:s+m]
        if s == 0:
            blk = [[G[i][j] for j in range(m)] for i in range(m)]
        else:
            A = [[G[i][j] for j in range(s)] for i in range(s)]; Ai = inv(A)
            Bm = [[G[i][j] for j in range(s, s+m)] for i in range(s)]
            blk = [[G[s+i][s+j] - sum(Bm[a][i]*Ai[a][b]*Bm[b][j] for a in range(s) for b in range(s))
                    for j in range(m)] for i in range(m)]
        out.append(blk); s += m
    return out

def ratroot(q, k):
    def ir(n):
        r = round(n ** (1.0/k)) if n < 10**300 else None
        for c in range(max(0, r-3), r+4):
            if c**k == n: return c
        return None
    a, b = ir(q.numerator), ir(q.denominator)
    return None if a is None or b is None else F(a, b)

def need(c, msg):
    print(("  ok    " if c else "  FAIL  ") + msg, flush=True)
    if not c: sys.exit(1)

def rcov2_block(G, typ, a11=None):
    m = len(G); ldl(G)
    if typ == "Z1":
        return G[0][0] / 4
    if typ == "planar_obtuse":
        # Lagrange-Gauss reduction, then circumradius of acute Delaunay triangle
        a, b = [1, 0], [0, 1]
        n2 = lambda u: qf(G, u)
        ip = lambda u, v: sum(G[i][j]*u[i]*v[j] for i in range(2) for j in range(2))
        while True:
            if n2(a) > n2(b): a, b = b, a
            mu = ip(a, b) / n2(a); r = floorF(mu + F(1, 2))
            if r == 0: break
            b = [b[0] - r*a[0], b[1] - r*a[1]]
        if ip(a, b) > 0: b = [-b[0], -b[1]]
        A, Bn, C = n2(a), n2(b), ip(a, b)   # now C <= 0, |C| <= A/2 <= ... => triangle a, b, a+b... acute
        need(C <= 0 and A + C >= 0 and Bn + C >= 0, "planar: obtuse superbase from Gauss reduction")
        return A * Bn * (A + Bn + 2*C) / (4 * (A*Bn - C*C))
    if typ == "E8_even_unimod":
        t = ratroot(det(G), 8); need(t is not None, "E8: det is rational 8th power")
        M = [[x / t for x in r] for r in G]
        need(all(x.denominator == 1 for r in M for x in r) and all(M[i][i] % 2 == 0 for i in range(8))
             and det(M) == 1, "E8: G/t integral, even, unimodular, rank 8 (=> E8, R_cov^2 = t*1)")
        nr = len(enum(M, 2)); need(nr == 240, f"E8 sanity: {nr} roots")
        return t
    if typ in ("An_star_scaled", "Dn_star_scaled"):
        # identify via dual: c*G^{-1} must be even integral root lattice A_m (det m+1, m(m+1) roots)
        # or D_3 (=A_3).  For m=3 the claimed D3* equals A3*.
        Gi = inv(G); mins = enum(Gi, min(Gi[i][i] for i in range(m)))
        mn = min(qf(Gi, v) for v in mins); c = 2 / mn
        R = [[c*x for x in r] for r in Gi]
        integ = all(x.denominator == 1 for r in R for x in r) and all(R[i][i] % 2 == 0 for i in range(m))
        nroots = len(enum(R, 2)); dR = det(R)
        need(integ and dR == m + 1 and nroots == m*(m+1),
             f"{typ}: c*G^-1 even integral, det {dR}, {nroots} roots => root lattice A_{m}; G = c*(A_{m})^*")
        return c * F(m*(m+2), 12*(m+1))      # R_cov^2 of A_m^* where A_m has norm-2 roots
    if typ == "certified_orbit_block":
        need(a11 is not None, "orbit block: R_cov^2 of reference lattice supplied")
        return a11(G)
    need(False, "unknown block " + typ)

def main(path, a11_r2=None):
    t0 = time.time(); C = json.load(open(path))
    d = C["dim"]; K = C["k"]; ell = F(str(C.get("ell", 1)))
    G = [[F(x) for x in r] for r in C["G_L"]]; S = [[int(x) for x in r] for r in C["S"]]
    print(path, f"claim chi(R^{d},[1,{ell}]) <= {K}")
    need(all(G[i][j] == G[j][i] for i in range(d) for j in range(d)), "G_L symmetric")
    ldl(G); need(True, "G_L positive definite (LDL)")
    idx = abs(det(S)); need(idx == K, f"colour count = |det S| = {idx}")
    blocks = C["blocks"]; dims = [b["dim"] for b in blocks]; need(sum(dims) == d, f"blocks {dims}")
    R2 = F(0)
    for blk, b in zip(schur(G, dims), blocks):
        a11 = None
        if b["type"] == "certified_orbit_block":
            ref = [[F(x, b["G_den"]) for x in r] for r in b["G_num"]]
            def a11(Gb, ref=ref, b=b):
                U = b.get("unimodular_U", [[int(i == j) for j in range(len(ref))] for i in range(len(ref))])
                need(abs(det(U)) == 1, "orbit block: U unimodular")
                Gr = [[sum(U[a][i]*ref[a][bb]*U[bb][j] for a in range(len(U)) for bb in range(len(U)))
                       for j in range(len(U))] for i in range(len(U))]
                t = Gb[0][0] / Gr[0][0]
                need(all(Gb[i][j] == t*Gr[i][j] for i in range(len(U)) for j in range(len(U))),
                     f"orbit block: Schur block = {t} * reference Gram")
                return t * F(a11_r2)
        r2 = rcov2_block(blk, b["type"], a11)
        print(f"        block {b['type']} dim {len(blk)}: R_cov^2 = {r2} ~ {float(r2):.9f}")
        R2 += r2
    D2 = 4 * R2; print(f"        D^2 = {float(D2):.12f}")
    GS = [[sum(S[a][i]*G[a][b]*S[b][j] for a in range(d) for b in range(d) if S[a][i] and S[b][j])
           for j in range(d)] for i in range(d)]
    win = (1 + ell)**2 * D2
    ys = enum(GS, win); print(f"        window vectors (both signs): {len(ys)}  [{time.time()-t0:.1f}s]")
    W = {}
    for e in C["separations"]:
        W[tuple(int(x) for x in e["z"])] = [([int(x) for x in t["v"]], F(t["lam"])) for t in e["terms"]]
    worst = None
    for y in ys:
        z = tuple(sum(S[i][j]*y[j] for j in range(d)) for i in range(d))
        if z in W: terms = W[z]
        elif tuple(-x for x in z) in W: terms = [([-x for x in v], l) for v, l in W[tuple(-x for x in z)]]
        else: need(False, f"no witness for {z}")
        if any(l < 0 for _, l in terms) or not terms: need(False, f"bad multipliers for {z}")
        w = [sum(l*v[i] for v, l in terms) for i in range(d)]
        c = sum(l*qf(G, v) for v, l in terms)
        Gw = [sum(G[i][j]*w[j] for j in range(d)) for i in range(d)]
        gap = sum(z[i]*Gw[i] for i in range(d)) - c; ww = sum(w[i]*Gw[i] for i in range(d))
        if not (gap > 0 and ww > 0 and gap*gap > ell*ell*D2*ww):
            need(False, f"separation fails for z={z}")
        r = gap*gap/(D2*ww)
        if worst is None or r < worst: worst = r
    need(True, f"all {len(ys)} window vectors separated; min dist/D >= {float(worst)**0.5:.9f} > {ell}")
    print(f"VERIFIED chi(R^{d},[1,{ell}]) <= {K}   ({time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
