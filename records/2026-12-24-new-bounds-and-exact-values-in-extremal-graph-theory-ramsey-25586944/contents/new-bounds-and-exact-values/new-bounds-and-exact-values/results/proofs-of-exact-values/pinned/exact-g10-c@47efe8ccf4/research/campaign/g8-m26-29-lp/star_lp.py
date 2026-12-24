"""Star LP for a degree pair: a cheaper relaxation of nbhd_lp.  Variables: number of rows (columns) of degree D whose neighbours have a given degree multiset.
Constraints: 'cnt' class sizes; 'lab' edges between row degree d and column degree k counted from both sides agree;
'two' pairs at distance 2 <= all pairs; 'three',s,k: summing over the vertices w of degree k on side s the count "vertices at distance <= 2 ... 3":
for a column w of degree k, sum_{i in w} sum_{c through i, c != w} (|c|-1) <= m-k, i.e. sum_{i in w} S(i) <= m+k(k-2) with S(i) = sum_{c through i}(|c|-1);
summed over all columns of degree k this is sum_i t_k(i) S(i) <= n_k (m+k(k-2)).  The same with rows and columns exchanged.
A star is dropped only if it needs too many vertices or if centre + its s cheapest leaves meet < req edges."""
import itertools
from collections import Counter, defaultdict
import numpy as np, scipy.sparse as sp
import bounds
_c = {}
def stars(D, others, avail, req, room):
    key = (D, others, tuple(min(avail[x], D) for x in others), room, id(req) if False else tuple(req)); 
    if key in _c: return _c[key]
    out = []
    def go(i, left, s, r, t):
        if left == 0: out.append(tuple(t)); return
        for j in range(i, len(others)):
            x = others[j]
            if (x - 1) * left > r: break
            if s + x - 1 < req[len(t) + 1] or t.count(x) >= avail[x]: continue
            go(j, left - 1, s + x - 1, r - (x - 1), t + [x])
    go(0, D, D, room, []); _c[key] = out; return out
def model(R, C, m, n, e):
    q = bounds.table(m, n, e); CR, CC = Counter(R), Counter(C); V = []; rows = defaultdict(dict); cap = {}
    rr = [q[1][b] for b in range(n)]; rc = [q[a][1] for a in range(m)]
    for side, (A, B, room, rq) in enumerate(((CR, CC, m - 1, rr), (CC, CR, n - 1, rc))):
        size = (m, n)[side]
        for D in A:
            rows['cnt', side, D] = {}      # keep the class-size row even if no star exists (then it reads 0 = size: infeasible)
            for t in stars(D, tuple(sorted(B)), B, rq, room):
                v = len(V); V.append((side, D, t)); own = Counter(t); rows['cnt', side, D][v] = 1; S = sum(x - 1 for x in t); K = sorted(own)
                for x in K:
                    lab = ('lab', (D, x) if side == 0 else (x, D)); rows[lab][v] = own[x] * (1 - 2 * side); rows['three', side, x][v] = own[x] * S
                    for z in K:
                        if x <= z:
                            p = own[x] * own[z] if x < z else own[x] * (own[x] - 1) // 2
                            if p: rows['two', side, x, z][v] = p
        for x in B:      # x = degree of a vertex on the other side
            if ('three', side, x) in rows: cap['three', side, x] = B[x] * (size + x * (x - 2))
            for z in B:
                if ('two', side, x, z) in rows: cap['two', side, x, z] = B[x] * B[z] if x < z else B[x] * (B[x] - 1) // 2
    for k in cap: rows[k][len(V)] = 1; V.append(('slack',) + k)
    if not V: V.append(('slack', 'none'))
    keys = list(rows); rhs = [(CR, CC)[k[1]][k[2]] if k[0] == 'cnt' else cap.get(k, 0) for k in keys]; I = []; J = []; X = []
    for i, k in enumerate(keys):
        for j, x in rows[k].items(): I.append(i); J.append(j); X.append(x)
    return V, keys, np.array(rhs, float), sp.csr_matrix((X, (I, J)), shape=(len(keys), len(V)))
