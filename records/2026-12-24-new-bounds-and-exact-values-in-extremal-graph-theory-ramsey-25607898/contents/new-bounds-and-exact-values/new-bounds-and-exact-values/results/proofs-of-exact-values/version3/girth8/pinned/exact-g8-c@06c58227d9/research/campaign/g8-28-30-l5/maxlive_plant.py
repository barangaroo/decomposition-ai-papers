#!/usr/bin/env python3
"""maxlive_plant.py AUDIT SEED COUNT LIMIT : the whole CNF of step Q on real graphs.  Graph: the 40 x 40 incidence matrix of the symplectic quadrangle W(3) (4-regular, girth 8) without a few pairwise
unrelated rows or columns and without a random matching, so all degrees are 3 or 4.  Root = a line with the largest w of its side; lists = exactly the types that occur.
The CNF must be satisfiable.  A solver answer UNSAT is an error; 'undecided' (time limit) says nothing."""
import os, sys, random, itertools, subprocess, tempfile
from collections import Counter
A = sys.argv; AUD = os.path.abspath(A[1]); seed, cnt, lim = int(A[2]), int(A[3]), int(A[4])
src = open(os.path.dirname(os.path.abspath(__file__)) + '/maxlive.py').read(); i = src.index('def live('); j = src.index('\nif PLANT:'); exec(src[i:j]); mine = live
sys.argv = ['maxsat.py', '/tmp/dir28', '28', '30', '101']; __file__ = AUD + '/maxsat.py'; exec(open(__file__).read().split("\nif __name__=='__main__':")[0]); assert live is mine
P = []
for v in itertools.product(range(3), repeat=4):
    if any(v) and next(x for x in v if x) == 1: P.append(v)
form = lambda a, b: (a[0] * b[1] - a[1] * b[0] + a[2] * b[3] - a[3] * b[2]) % 3
LN = sorted({frozenset(p for p in P if p in (a, b) or any(tuple((s * x + r * y) % 3 for x, y in zip(a, b)) == p for s in (1, 2) for r in (1, 2))) for a, b in itertools.combinations(P, 2) if form(a, b) == 0}, key=sorted)
assert len(P) == len(LN) == 40 and all(len(l) == 4 for l in LN)
rnd = random.Random(seed); st = Counter()
while st['graphs'] < cnt:
    G = [[int(p in l) for p in P] for l in LN]
    for _ in range(2):                                  # transpose twice: remove pairwise unrelated rows, then columns
        rnd.shuffle(G); keep = []; used = set(); k = rnd.randint(0, 9)
        for r in G:
            s = {j for j, x in enumerate(r) if x}
            if k and not s & used and sum(r) == 4: used |= s; k -= 1
            else: keep.append(r)
        G = [list(z) for z in zip(*keep)]
    ed = [(a, b) for a in range(len(G)) for b in range(len(G[0])) if G[a][b]]; rnd.shuffle(ed); stop = rnd.randint(0, 40)
    for a, b in ed[:stop * 4]:
        if sum(G[a]) == 4 and sum(r[b] for r in G) == 4: G[a][b] = 0
    r = list(map(sum, G)); c = [sum(z) for z in zip(*G)]
    if not set(r) | set(c) <= {3, 4}: continue
    m, n, e = len(r), len(c), sum(r); U = lambda a, b: a * b; ty = list(map(set, typ(G))); st['graphs'] += 1
    for sd in (0, 1):
        top = max(map(W, ty[sd])); T = rnd.choice(sorted(t for t in ty[sd] if W(t) == top)); F, X, deg = cnf2(sorted(r), sorted(c), sd, len(T), T, e)
        live(F, X, deg, [F.cols[q].ge(4) for q in range(len(X[0]))], ty[sd], ty[1 - sd])
        with tempfile.TemporaryDirectory(dir=os.environ.get('AUDIT_TMP', '/tmp')) as d:
            open(d + '/f', 'w').write(F.text()); rc = subprocess.run([AUD + '/../../../f42-work/bin/cadical', '-q', '-n', '--sat', '-t', str(lim), d + '/f']).returncode
        st[{10: 'satisfiable', 20: 'ERROR: unsatisfiable'}.get(rc, 'undecided')] += 1
        if rc == 20: print('LOST', r, c, sd, T, flush=True)
print(dict(st))
