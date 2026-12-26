"""Lemma 1/2 and the root lists, recomputed with own code; pysat exact-count check; runner facts."""
import sys, itertools, random
from collections import Counter
sys.path.insert(0, '..'); import enc4
def mytypes(R, y):   # brute force over 4 labelled points, straight from the definition (no monotone cut)
    c = Counter(R); S = set()
    pr = [(d, f) for d in c for f in range(0, d)]
    for t in itertools.combinations_with_replacement(pr, 4):
        if any(Counter(d for d, f in t)[d] > c[d] for d in c): continue
        ball = 4
        for d, f in t: ball += 3 * f + 2 * (d - 1 - f)
        if ball <= len(R) and 1 + sum(f for d, f in t) <= y: S.add(tuple(sorted(t, reverse=True)))
    return S
def minsum(R, y):    # exact minimum of sum_c score(c) over all q (0<=q_v<=d_v, sum q = 4y), by dynamic programming
    D = {0: 0}
    for d in R:
        N = {}
        for s, v in D.items():
            for q in range(0, min(d, 4 * y - s) + 1):
                w = v + q * (2 * (d - 3) + q - 1)
                if w < N.get(s + q, 10**9): N[s + q] = w
        D = N
    return D.get(4 * y)
if __name__ == '__main__':
    rnd = random.Random(5); n = tight = 0
    for _ in range(400):
        M = rnd.randrange(20, 34); R = sorted((rnd.choice([3, 3, 3, 4, 4, 5]) for _ in range(M)), reverse=True); y = rnd.randrange(1, 14); m = minsum(R, y); assert m is not None
        s = -(-m // y); assert enc4.smin(R, y) <= s, (R, y); tight += enc4.smin(R, y) == s; n += 1
        if n <= 15:
            T = enc4.types(R, y); assert len(T) == len(set(T)) and set(T) == mytypes(R, y)
            assert set(enc4.roots(R, y)) >= {t for t in mytypes(R, y) if sum(2 * (d - 3) + f for d, f in t) * y >= m}
    print('types equal brute force: 15 pairs; smin <= exact bound: %d pairs, equal in %d' % (n, tight))
    for R, y in [([4]*13+[3]*11, 4), ([4]*10+[3]*14, 5), ([5]+[4]*11+[3]*12, 4), ([4]*12+[3]*12, 6)]:
        m = minsum(R, y); mine = {t for t in mytypes(R, y) if sum(2 * (d - 3) + f for d, f in t) * y >= m}
        print(Counter(R), y, 'exact sum', m, 'mine', len(mine), 'roots', len(enc4.roots(R, y)), 'equal', mine == set(enc4.roots(R, y)))
    print(enc4.roots([4]*13+[3]*11, 4))
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical153
    for n in range(1, 8):
        for b in range(n + 1):
            lits = [(-1)**i * (i + 1) for i in range(n)]; c = CardEnc.equals(lits=lits, bound=b, top_id=50, encoding=EncType.seqcounter)
            assert all(abs(x) <= n or x < 0 and -x > 50 or x > 50 for q in c.clauses for x in q)
            with Cadical153(bootstrap_with=c.clauses + [[99999]]) as S:
                for v in itertools.product([1, -1], repeat=n): a = [s * (i + 1) for i, s in enumerate(v)]; assert S.solve(assumptions=a) == (sum(l in a for l in lits) == b), (n, b)
    print('CardEnc.equals exact for n<=7, all bounds, mixed signs, top_id respected')
