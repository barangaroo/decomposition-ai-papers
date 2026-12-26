"""For every known extremal graph: its true type counts must satisfy the star LP and the neighbourhood LP exactly (all equalities, all slacks >= 0)."""
import glob, re, sys
from collections import Counter
from multiprocessing import Pool
import bounds, nbhd_lp as L, star_lp as S1
from validate import dec
def go(f):
    m, n, e = map(int, re.search(r'm(\d+)_n(\d+)_e(\d+)', f).groups()); A = dec(open(f).read().split()[0]); col = {}
    for s in range(len(A)):
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            x = st.pop()
            for y in A[x]:
                if y not in col: col[y] = 1 - col[x]; st.append(y)
    X = [v for v in col if not col[v]]; Y = [v for v in col if col[v]]
    if len(X) != m: X, Y = Y, X
    d = lambda v: len(A[v])
    if min(map(d, X + Y)) < 1 or max(map(d, X + Y)) > 7: return 'skip'
    full = Counter(); star = Counter()
    for s, P in ((0, X), (1, Y)):
        for v in P:
            full[s, d(v), tuple(sorted((d(w), tuple(sorted(d(x) for x in A[w] if x != v))) for w in A[v]))] += 1; star[s, d(v), tuple(sorted(d(w) for w in A[v]))] += 1
    for M, N in ((L, full), (S1, star)):
        V, K, h, B = M.model([d(v) for v in X], [d(v) for v in Y], m, n, e); B = B.tocsr(); left = Counter(N); x = [0] * len(V)
        for i, v in enumerate(V):
            if v[0] != 'slack':
                q = (v[0], v[1], tuple(sorted(v[2]))); x[i] = left.pop(q, 0)
        assert not left, (f, M.__name__, 'type missing', left)
        for i, k in enumerate(K):
            r = B.getrow(i); s = sum(int(c) * x[j] for j, c in zip(r.indices, r.data)); assert (s == h[i]) if k[0] in ('cnt', 'lab') else s <= h[i], (f, M.__name__, k, s, h[i])
    return 'ok'
if __name__ == '__main__':
    F = sorted(glob.glob(bounds.HERE + '/../../results/bipartite-girth8-rect/certs/*.g6'))
    with Pool(2) as p: print('LP check on known graphs:', dict(Counter(p.map(go, F, chunksize=4))))
