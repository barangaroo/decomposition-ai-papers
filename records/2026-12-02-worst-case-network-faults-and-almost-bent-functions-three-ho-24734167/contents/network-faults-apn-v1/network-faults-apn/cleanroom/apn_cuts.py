"""Clean-room check of the APN/AB three-hop vertex threshold (gate referee).

For f: F_2^n -> F_2^n with f(0)=0, S={(x,f(x))}, D=S\{0}, Cayley graph on F_2^{2n}.
For every nonadjacent target z != 0: exact 3-hop vertex cut kappa(0,z) = |common nbrs| + max matching
(bipartite König; valid since every <=3 path is 0-c-z or 0-x-y-z with x in N(0), y in N(z)).
Independently count m(z) (unordered distinct S-triples summing to z) and i(z) (z = sum of two distinct
elements of D) by direct enumeration, and compare kappa == 3m - i.  Also compute differential
uniformity and Walsh spectrum (AB test).  Threshold T = min kappa over nonadjacent z.
"""
import sys, itertools, json
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from gf2n import Field, wht


def diff_uniformity(fv):
    q = len(fv); x = np.arange(q); best = 0
    for a in range(1, q):
        best = max(best, np.bincount(fv[x ^ a] ^ fv, minlength=q).max())
    return best


def walsh_values(fv, F):
    q = len(fv); vals = set()
    for b in range(1, q):
        comp = 1 - 2 * F.tr(F.mul(np.full(q, b), fv))   # (-1)^{Tr(b f(x))}
        w = wht(comp.astype(np.int64))
        vals |= set(np.abs(w).tolist())
    return sorted(vals)


def analyse(n, fv, F, label, full_check=True):
    q = 1 << n; Q = q * q
    S = np.array([x | (int(fv[x]) << n) for x in range(q)], dtype=np.int64)
    assert S[0] == 0
    D = S[1:]
    inS = np.zeros(Q, bool); inS[S] = True
    inD = np.zeros(Q, bool); inD[D] = True
    # m(z): unordered distinct triples of S
    m = np.zeros(Q, np.int64)
    for i in range(q):
        for j in range(i + 1, q):
            s2 = S[i] ^ S[j]
            ks = S[j + 1:]
            np.add.at(m, s2 ^ ks, 1)
    # i(z): z = a+b, a!=b in D (unordered)
    ii = np.zeros(Q, np.int64)
    for a in range(len(D)):
        np.add.at(ii, D[a] ^ D[a + 1:], 1)
    assert ii.max() <= 1, "pair sums not unique: not Sidon"
    outside = np.nonzero(~inS)[0]
    # every distinct triple lands outside S (Sidon)
    assert m[inS].sum() == 0
    kappa = {}
    mism = 0
    for z in outside:
        Nz = D ^ z
        common = np.intersect1d(D, Nz)
        L = np.setdiff1d(D, common); R = np.setdiff1d(Nz, common)
        # edges x~y iff x^y in D
        X = (L[:, None] ^ R[None, :])
        A = inD[X]
        if A.any():
            mat = csr_matrix(A.astype(np.int8))
            mm = maximum_bipartite_matching(mat, perm_type='column')
            msize = int((mm >= 0).sum())
        else:
            msize = 0
        k = len(common) + msize
        kappa[int(z)] = k
        if k != 3 * m[z] - ii[z]:
            mism += 1
    T = min(kappa.values())
    mo = m[outside]
    res = dict(label=label, n=n, q=q, diff_unif=int(diff_uniformity(fv)),
               walsh_abs_values=walsh_values(fv, F), threshold_T=int(T),
               q_over_2_minus_2=q // 2 - 2, kappa_eq_3m_minus_i_mismatches=mism,
               targets=len(outside), m_min=int(mo.min()), m_max=int(mo.max()),
               m_mean_x6=float(mo.mean() * 6), m_const=bool(mo.min() == mo.max()),
               n_targets_i1=int(ii[outside].sum()))
    return res


def funcs(n, F):
    q = 1 << n; x = np.arange(q)
    out = {}
    def pw(d):
        return F.power(x, d)
    out['gold3'] = pw(3)
    for j in range(2, n):
        from math import gcd
        if gcd(j, n) == 1 and j <= n // 2:
            out[f'gold{2**j+1}'] = pw(2 ** j + 1)
    for k in range(2, n):
        from math import gcd
        if gcd(k, n) == 1 and k <= n // 2:
            out[f'kasami{4**k-2**k+1}'] = pw(4 ** k - 2 ** k + 1)
    if n % 2 == 1 and n >= 5:
        out[f'welch{2**((n-1)//2)+3}'] = pw(2 ** ((n - 1) // 2) + 3)
        if n % 4 == 1:
            out['niho'] = pw(2 ** ((n - 1) // 2) + 2 ** ((n - 1) // 4) - 1)
        else:
            out['niho'] = pw(2 ** ((n - 1) // 2) + 2 ** ((3 * n - 1) // 4) - 1)
    out['inverse'] = pw(q - 2)
    if n == 5:
        out['dobbertin29'] = pw(16 + 8 + 4 + 2 - 1)
    return out


if __name__ == '__main__':
    ns = [int(a) for a in sys.argv[1:]] or [3, 5]
    allres = []
    for n in ns:
        F = Field(n)
        for lab, fv in funcs(n, F).items():
            r = analyse(n, fv.astype(np.int64), F, lab)
            print(json.dumps(r)); sys.stdout.flush()
            allres.append(r)
