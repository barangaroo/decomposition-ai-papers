"""Second implementation of the finite and compact parts, in double precision (not a proof: rounding errors are not controlled).
Written by an AI agent that had only the statements and proofs, not first.py; later merged into one file.
Blocks: rows of T_L by its own recursion, bounds (10) and Corollary 14 for 32 <= L <= 2100 and for larger L near powers of 2.
Chains: dynamic programming and the inequalities (6), (7) for all N <= 40000.   Region: own covers for Proposition 15(ii)."""
import math, sys
import numpy as np
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
S = 1+math.sqrt(2); p = math.log2(S); a2 = 1/S**2; cc = np.concatenate
def J(x, y): return (x+y+math.sqrt(x*x+6*x*y+y*y))/2
def G(B, A): return B+2*A+(-B+np.sqrt(B*B+8*A*B))/2
Ac = {1: 1.0}; Tc = {}
def A(L):
    if L not in Ac: Ac[L] = J(A(L//2), A(L-L//2))
    return Ac[L]
def Z(L): return A(L//2)*A(L-L//2)/A(L)
def lam(L, y): return (1/Z(L)-1/y)/(1/Z(L)+1/A(L))
def mix(L, l):
    if L == 1: return [np.ones(1), np.ones(1)]+[np.zeros(1)]*4
    x, g, o, m, al, t = T(L); return [l+(1-l)*x, l+(1-l)*g, o, l*o+(1-l)*m, l*o+(1-l)*al, l*o+(1-l)*t]
def T(L):
    if L in Tc: return Tc[L]
    q, r = L//2, L-L//2; z = Z(L); f = A(r)/z; lp = lam(q, z) if q > 1 else .5; lr = lam(r, z) if r > 1 else .5
    assert 0 < lp < 1 and 0 < lr < 1 and (q == 1 or r == 1 or .25 < lp*lr/((1-lp)*(1-lr))), L
    P = mix(q, lp); Q = mix(r, lr); ep = P[0][-1]; er = Q[0][-1]; c = A(L)-A(q)
    if q > 1: x = np.array([Q[0].min(), Q[0].max()]); assert ((f*P[3][:-1, None]+P[4][:-1, None]*x+.5*(P[2]-P[4])[:-1, None]*(1-x)) > 0).all(), L
    if r > 1: g = np.array([P[1].min(), P[1].max()]); assert ((Q[3][:-1, None]/f+Q[5][:-1, None]*g+.5*(Q[2]-Q[5])[:-1, None]*(1-g)) > 0).all(), L
    Tc[L] = [cc([f*P[0], -(ep*Q[0]+.5*(1-ep)*(1-Q[0]))]), cc([-f*(P[1]*er+.5*(1-P[1])*(1-er)), Q[1]]), cc([P[2]+c, Q[2]]), cc([f*f*P[3], Q[3]]),
             cc([-f*(P[4]*er+.5*(P[2]-P[4])*(1-er)), Q[4]]), cc([f*P[5], -(ep*Q[5]+.5*(1-ep)*(Q[2]-Q[5]))])]
    return Tc[L]
def blocks():
    Ls = list(range(32, 2101))+[2**k+e for k in range(12, 16) for e in (-1, 0, 1)]; w = 0
    for L in Ls:
        k0 = L.bit_length()-1; ks = [k0]+([k0-1] if L == 2**k0 and k0 > 5 else [])
        for K in (2*L-1, 2*L, 2*L+1):
            l = lam(L, Z(K)); x, g, o, m, al, t = mix(L, l); o = o[:-1]; m, al, t, g = m[:-1]/o, al[:-1]/o, t[:-1]/o, g[:-1]; assert min(x.min(), al.min(), t.min()) > 0 and max(al.max(), t.max()) <= 1+1e-12
            for k in ks: e = 2.**-k; w = max(w, abs(l-.5)/e/.28, abs(3*x[-1]-1)/e/1.2, x.max()/2**(k-5)/8.9, (1-3*al.min())/e/2.4, (1-3*t.min())/e/2.4, g.max()/1.04, .03/g.min() if g.min() > 0 else 9, .49/m.min())
        if L >= 64:
            x, g, o, m, al, t = T(L); o = o[:-1]; q = cc([al[:-1]/o, t[:-1]/o]); assert x.min() >= -.51 and abs(x[-1]+1/3) < .001 and -.88 <= g[:-1].min() and g[:-1].max() <= 1.08 and q.min() >= -.36 and q.max() <= 1+1e-12 and m.min() >= 0, L
    assert w <= 1; print(f"blocks: bounds (10) and Corollary 14 hold for {len(Ls)} values of L up to {max(Ls)}; largest ratio to an allowed bound {w:.4f}")
def chains(N):
    Af = np.array([0.]+[A(L) for L in range(1, N+1)]); B = np.zeros(N+1); B[0] = 1; pre = np.zeros(N+1, int)
    for n in range(1, N+1):
        v = G(B[n-1::-1] if n > 1 else B[:1], Af[1:n+1]); k = int(v.argmax()); B[n] = v[k]; pre[n] = k+1; assert (v > v[k]*(1-1e-13)).sum() == 1, n
    C = {}; st = {}; mn = [9.]*5
    def bnd(L):
        if L >= 64: return -.51, 9e9, -1/3-.001, -1/3+.001, -.88, 1.08, -.36, 1, [(0, -.36), (0, 1)]
        if L not in C: x, g, o, m, al, t = T(L); o = o[:-1]; C[L] = (x.min(), x.max(), x[-1], x[-1], g[:-1].min(), g[:-1].max(), (al[:-1]/o).min(), (al[:-1]/o).max(), list(zip(m[:-1]/o, t[:-1]/o)))
        return C[L]
    for n in range(1, N+1):
        L = int(pre[n]); j = n-L; Bj = B[j]; AL = Af[L]; y = (-Bj+math.sqrt(Bj*Bj+8*AL*Bj))/4; u = y/AL; assert .33 < u < .68
        if j:
            yb, g0, g1, a0, a1 = st[j]; l = (1/yb-1/y)/(1/yb+1/Bj); assert 0 < l < 1 and pre[j] <= L; g0 = min(1, l+(1-l)*g0); g1 = max(1, l+(1-l)*g1); a0 = l+(1-l)*a0; a1 = max(l, l+(1-l)*a1); assert g0 > -.3 and g1 < 1.15 and a0 >= 0 and a1 <= 1
            mn[0] = min(mn[0], l)
            if n > 8000: assert l > .44 and L > 2000 and pre[j] >= 64
        else: g0 = g1 = 1; assert L <= 2
        if L > 1:
            de = Z(L)/AL; la = (1-de/u)/(1+de); assert 0 < la < 1; mn[1] = min(mn[1], la); x0, x1, n0, n1, c0, c1, e0, e1, rows = bnd(L); xl = min(1, la+(1-la)*x0); n0 = la+(1-la)*n0; n1 = la+(1-la)*n1
            if j: mn[2] = min(mn[2], l/u+min(a0*xl, a1*xl))
            for m, t in rows:
                for g in (g0, g1): mn[3] = min(mn[3], la+(1-la)*m+g*(la+(1-la)*t)/u)
            ga = [la+(1-la)*c0, la+(1-la)*c1]; aa = [la+(1-la)*e0, la+(1-la)*e1]
        else: n0 = n1 = 1; ga = []; aa = []
        g = [-x*g/u for x in (n0, n1) for g in (g0, g1, 1)]+ga; al = [0]+aa+([-x*a*w/u for x in (n0, n1) for a in (a0, a1) for w in (0, u*u)] if j else []); st[n] = (y, min(g), max(g), min(al), max(al))
    assert min(mn) > 0; print(f"chains: all N <= {N}: smallest weights {mn[0]:.4f} (chain), {mn[1]:.4f} (block); smallest values in (6), (7): {mn[2]:.4f}, {mn[3]:.4f}")
def region(F=.9928):
    b = lambda v: 2*v*v/(1-v); W = np.linspace(.02, .5, 97); d = 1/4000; eps = 1e-9
    v = np.linspace(0, .33, 40001); lo, hi = v[:-1], v[1:]; be = np.zeros(len(lo))
    for t in W: be = np.maximum(be, G(G(b(lo), max(t-d, 0)**p), (1-t-d)**p))
    m1 = (F*be-G(b(hi), 1)).min(); assert m1 > eps
    nu, nt = 350, 500; U = np.linspace(.33, .68, nu+1); R = np.linspace(0, .5, nt+1); i, j = np.meshgrid(np.arange(nu), np.arange(nt), indexing='ij'); u0, u1, t0, t1 = U[i.ravel()], U[i.ravel()+1], R[j.ravel()], R[j.ravel()+1]; tot = 0
    for dep in range(12):
        K = (t1/(1-t1))**p/(F*(1-u1)); vv = (-K+np.sqrt(K*K+4*K))/2; lb = (1/u1-vv*(1-u0)/np.where(vv < 1, 1-vv, 1e-9))/(1/u0+(1-u0)/2); good = (vv < .68-eps) & (lb > .44+eps); val = G(G(b(u1)*t1**p, t1**p), (1-t0)**p); Bl = b(u0)*t0**p; be = G(Bl, 1)
        for t in W: be = np.maximum(be, G(G(Bl, (t-d)**p), (1-t-d)**p))
        bad = ~(good | ((F*be > val+eps) & (t0 > 0))); tot += len(u0)
        if not bad.any(): break
        u0, u1, t0, t1 = u0[bad], u1[bad], t0[bad], t1[bad]; um, tm = (u0+u1)/2, (t0+t1)/2; u0, u1, t0, t1 = np.r_[u0, um, u0, um], np.r_[um, u1, um, u1], np.r_[t0, t0, tm, tm], np.r_[tm, tm, t1, t1]
    assert not bad.any(); print(f"region: (i) smallest margin {m1:.5f}; (ii) all {tot} boxes decided")
if __name__ == "__main__": blocks(); chains(40000); region(); print("CROSS-CHECK: blocks, chains and region agree with the paper (double precision)")
