"""Clean-room exact exclude multiplicities for the inverse function graph S={(x,x^{-1})} (0^{-1}=0)
on F_{2^n}, and the 3-hop vertex threshold T = min_z (3 m(z) - i(z)) over outside targets.
Method (referee's own derivation, independent of the lab's elliptic parametrisation):
  N(a,b) = #{ordered (x,y,z): x+y+z=a, inv x+inv y+inv z=b}
         = q + q^-2 * sum_{u,v != 0} K(uv)^3 (-1)^{Tr(ua+vb)},  K(c)=sum_x (-1)^{Tr(x + c inv x)}.
  a=1: N(1,b) = q + q^-2 [ sum_{c!=0} K(c)^3 K(cb) - sum_{c!=0} K(c)^3 ]
       sum_c K(c)^3 K(cb) = WHT_Tr[ F o inv ](b),  F = WHT_Tr[K^3 * 1_{c!=0}],  K = WHT_Tr[(-1)^{Tr(inv y)}].
  a=0: N(0,b) = q - q^-2 sum_{c!=0} K(c)^3  (b != 0).
Scaling (x,y)->(lx, y/l) maps target (a,b) to (1,ab); so classes are (1,b) (q-1 targets each) and (0,1).
Exact integer arithmetic throughout (int64 with hi/lo split, Python ints for the last combination);
divisibility by q^2 and by 6 are asserted.  Optional brute force for small n.
"""
import sys, json, time
import numpy as np
from gf2n import Field, wht


def phi(F):
    """phi(b)_i = Tr(b * x^i), so Tr(b s) = popcount(phi(b) & s) mod 2."""
    q = F.q; b = np.arange(q, dtype=np.int64); out = np.zeros(q, np.int64)
    for i in range(F.n):
        out |= F.tr(F.mul(b, np.full(q, 1 << i))) << i
    return out


def table(n, brute=False):
    F = Field(n); q = F.q
    x = np.arange(q, dtype=np.int64)
    inv = F.inv(x)
    ph = phi(F)
    h = 1 - 2 * F.tr(inv)                       # (-1)^{Tr(inv y)}
    K = wht(h)[ph]                              # K(c) for all c
    assert K[0] == 0
    K3 = K ** 3; K3[0] = 0
    sumK3 = int(K3.astype(object).sum())
    Fw = wht(K3)[ph]                            # F(w) = sum_c K(c)^3 (-1)^{Tr(cw)}
    G = Fw[inv]                                 # F o inv
    lo = G & ((1 << 31) - 1); hi = G >> 31
    Whi = wht(hi)[ph]; Wlo = wht(lo)[ph]
    corr = Whi.astype(object) * (1 << 31) + Wlo.astype(object)   # sum_c K^3 K(cb)
    num = corr - sumK3
    q2 = q * q
    assert all(int(v) % q2 == 0 for v in num)
    N1 = np.array([q + int(v) // q2 for v in num], dtype=np.int64)   # N(1,b)
    N0 = q - sumK3 // q2
    assert (-sumK3) % q2 == 0
    b = x
    outside = b != 1
    assert (N1[outside] % 6 == 0).all() and N0 % 6 == 0
    m1 = N1 // 6; m0 = N0 // 6
    # i(1,b): b = 1/(x^2+x) for x not in {0,1}
    i1 = np.zeros(q, np.int64)
    xs = x[2:]
    i1[F.inv(F.mul(xs, xs) ^ xs)] = 1
    cut = 3 * m1 - i1
    mus = m1[outside]; cuts = cut[outside]
    T = int(min(cuts.min(), 3 * m0))
    mu_min = int(min(mus.min(), m0))
    # count of targets (as normalized classes b, plus axis class (0,1))
    res = dict(n=n, q=q, T=T, mu_min=mu_min, ceilT3=-(-T // 3), m_axis=int(m0),
               n_b_attaining_T=int((cuts == T).sum()) + int(3 * m0 == T),
               mean_m_x6=float((mus.sum() * (q - 1) + m0 * (q - 1)) / (q * (q - 1)) * 6))
    if brute:
        S = np.stack([x, inv], 1)
        cnt = {}
        # brute: all ordered (x,y) -> z=1+x+y, b = inv x + inv y + inv z
        X, Y = np.meshgrid(x, x, indexing='ij'); X = X.ravel(); Y = Y.ravel()
        Z = 1 ^ X ^ Y
        B = inv[X] ^ inv[Y] ^ inv[Z]
        Nb = np.bincount(B, minlength=q)
        assert (Nb[outside] == N1[outside]).all(), 'brute mismatch a=1'
        Z0 = X ^ Y; B0 = inv[X] ^ inv[Y] ^ inv[Z0]
        assert (B0 == 1).sum() == N0, 'brute mismatch a=0'
        # brute i(1,b)
        Xp = x[(x != 0)]; Yp = 1 ^ Xp; ok = (Yp != 0) & (Yp != Xp)
        ib = np.zeros(q, np.int64); ib[inv[Xp[ok]] ^ inv[Yp[ok]]] = 1
        assert (ib == i1).all()
        res['brute_ok'] = True
    return res


if __name__ == '__main__':
    ns = [int(a) for a in sys.argv[1:]]
    for n in ns:
        t = time.time()
        r = table(n, brute=(n <= 11))
        r['secs'] = round(time.time() - t, 1)
        print(json.dumps(r)); sys.stdout.flush()
