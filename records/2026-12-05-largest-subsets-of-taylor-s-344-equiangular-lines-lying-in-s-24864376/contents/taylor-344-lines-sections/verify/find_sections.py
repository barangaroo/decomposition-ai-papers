"""Exploratory search (not part of the proof): find sections of rank 41 and 40 from pairs and triples of minimum codewords and write them to witness files."""
import numpy as np, itertools
from taylor import INFTY, N, code, exceptional_orbits, gram, normalized_replay, packed
from taylor_d3 import orbit_census
from taylor_rank_four_witness import exact_rank
M = gram()
basis = code(M)
seeds = []
for e in exceptional_orbits():
    seeds.extend(normalized_replay(basis, e, collect_words=True))
words, reps = orbit_census(seeds)
def modrank(idx, p=101):
    A = (M[np.ix_(idx, idx)] % p).astype(np.int64)
    r = 0; n = A.shape[0]
    for c in range(n):
        piv = np.flatnonzero(A[r:, c])
        if not len(piv): continue
        k = piv[0] + r
        A[[r, k]] = A[[k, r]]
        A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        A[r+1:] = (A[r+1:] - A[r+1:, c, None] * A[r]) % p
        r += 1
        if r == n: break
    return r
a = reps[0]
found2 = found3 = None
for b in words:
    if b == a: continue
    if bin(a | b).count('1') == 144:
        z = [i for i in range(N) if not ((a | b) >> i) & 1]
        r = modrank(z)
        if r <= 41:
            found2 = z; print('pair rank', r); break
print('pair found', found2 is not None)
cnt = 0
ws = [w for w in words if w != a and bin(a | w).count('1') <= 176]
for b, c in itertools.combinations(ws, 2):
    u = a | b | c
    if bin(u).count('1') == 176:
        cnt += 1
        z = [i for i in range(N) if not (u >> i) & 1]
        r = modrank(z)
        if r <= 40:
            found3 = z; print('triple rank', r, 'after', cnt); break
        if cnt > 2000: break
print('triple found', found3 is not None, cnt)
for name, z in (('found-rank41-section.txt', found2), ('found-rank40-section.txt', found3)):
    if z:
        open(name, 'w').write(' '.join(map(str, z)) + '\n')
        print(name, len(z), 'exact rank', exact_rank(M[np.ix_(z, z)]))
