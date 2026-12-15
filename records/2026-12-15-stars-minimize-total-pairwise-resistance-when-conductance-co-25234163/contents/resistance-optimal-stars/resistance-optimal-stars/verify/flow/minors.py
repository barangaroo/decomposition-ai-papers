"""Independent check by all vertex labels and principal minors over Z[z]."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import hashlib
import os
import sys
from flint import fmpz_mpoly_ctx
from joblib import Parallel, delayed


def supports(n, m):
    """Classify tuples using the multiset of incidence words, no atlas."""
    counts = {}
    for w in permutations(combinations(range(n), 2), m):
        adj = [0]*n
        word = [0]*n
        for j, (a,b) in enumerate(w):
            adj[a] |= 1<<b
            adj[b] |= 1<<a
            word[a] |= 1<<j
            word[b] |= 1<<j
        seen = 1
        for _ in range(n):
            for i in range(n):
                if seen & (1<<i):
                    seen |= adj[i]
        if seen+1 != 1<<n:
            continue
        key = tuple(sorted(word))
        assert len(set(key)) == n
        counts[key] = 1+counts.get(key, 0)
    assert len(counts)>0 and set(counts.values()) == {factorial(n)}
    return list(counts)


def verify(n, m, key):
    R = fmpz_mpoly_ctx.get(tuple('g'+str(i) for i in range(m)))
    g = R.gens()
    u = [sum(g[i:]) for i in range(m)]
    y = [(8-m)*v+sum(u) for v in u]
    diag = [v**2 for v in y]
    L = [[R.constant(0) for _ in range(n)] for _ in range(n)]
    for j, weight in enumerate(diag):
        a,b = [i for i in range(n) if key[i] & (1<<j)]
        L[a][a] += weight
        L[b][b] += weight
        L[a][b] -= weight
        L[b][a] -= weight
    def det(rows, cols):
        if len(rows) == 1:
            return L[rows[0]][cols[0]]
        return sum((-1)**j * L[rows[0]][c] * det(rows[1:], cols[:j]+cols[j+1:])
                   for j, c in enumerate(cols) if L[rows[0]][c])
    den = det(list(range(n-1)), list(range(n-1)))
    num = sum(det(v,v) for v in combinations(range(n), n-2))
    total = sum(y)
    k = 80 if n == 4 else 250
    p = 8*total**4*num - k*(7*total**2+n*sum(diag))*den
    assert p and all(c>0 for c in p.coeffs())
    c = p.to_dict()
    assert all(sum(x)==2*n for x in c)
    cycle = all(x.bit_count()==2 for x in key)
    assert ((0,)*(m-1)+(2*n,) not in c) == cycle
    if cycle:
        for i in range(m-1):
            special = [0]*m
            special[i],special[-1] = 2,2*n-2
            assert c[tuple(special)]>0
    return int(cycle)


def batch(n, m, words, cache, start, resume):
    block = words[start:start+32]
    digest = hashlib.sha256(repr(block).encode()).hexdigest()
    checkpoint = cache / (str(start)+'.txt')
    if resume and checkpoint.exists():
        h, size, win = checkpoint.read_text().split()
        assert h == digest and int(size)==len(block)
        return int(size), int(win)
    win = sum(verify(n, m, key) for key in block)
    tmp = checkpoint.with_suffix('.tmp')
    tmp.write_text(f'{digest} {len(block)} {win}\n')
    tmp.replace(checkpoint)
    return len(block), win


if __name__ == '__main__':
    source=Path(__file__).resolve()
    dest=source.parents[1]/'scratch'/('minors-'+hashlib.sha256(source.read_bytes()).hexdigest()[:12])
    for n,m in [(4,4),(5,5),(5,6)]:
        words=supports(n,m)
        cache=dest/f'{n}-{m}'
        cache.mkdir(parents=True,exist_ok=True)
        rows=Parallel(n_jobs=16)(delayed(batch)(n,m,words,cache,j,'--resume' in sys.argv)
                                 for j in range(0,len(words),32))
        assert sum(r[0] for r in rows)==len(words)
        assert sum(r[1] for r in rows)==(factorial(n-1)//2 if n==m else 0)
        print('minors',n,m,len(words),sum(r[1] for r in rows),flush=True)
