"""Root types recounted for (R,y,z): own brute force from the definition, own exact minimum of the score sum (DP), compared with enc42 and with the finished rows."""
import sys, itertools, csv, random, hashlib, os
from collections import Counter
sys.path.insert(0, '..'); import enc42
from audit import minsum
def mine(R, y, z):
    c = Counter(R); S = set(); m = minsum(R, y); L = [(d, *k) for d in c for k in itertools.product(range(d), repeat=2) if sum(k) <= d - 1]
    for t in itertools.combinations_with_replacement(L, 4):
        k = Counter(p[0] for p in t); sizes = [s for d, f, h in t for s in [4]*f + [2]*h + [3]*(d-1-f-h)]
        if all(k[d] <= c[d] for d in k) and sizes.count(4) + 1 <= y and sizes.count(2) <= z and 4 + sum(s - 1 for s in sizes) <= len(R): S.add(tuple(sorted(t, reverse=True)))
    return S, {t for t in S if y * sum(2*(d-3) + f for d, f, h in t) >= m}
rnd = random.Random(4)
for i in range(12):
    M = rnd.randrange(18, 28); R = sorted((rnd.choice([3,3,3,4,4,5]) for _ in range(M)), reverse=True); y = rnd.randrange(1, 8); z = rnd.randrange(0, 5); a, r = mine(R, y, z); assert a == set(enc42.types(R, y, z)) and len(a) == len(enc42.types(R, y, z)) and r <= set(enc42.roots(R, y, z))
print('types = brute force, roots complete: 12 random (R,y,z)')
R = [4]*11 + [3]*13; a, r = mine(R, 6, 1); e = enc42.roots(R, 6, 1); print('4^11 3^13 y=6 z=1: own root types', len(r), 'of', len(a), '; enc42', len(e), 'equal', r == set(e), 'smin', enc42.smin(R, 6))
rows = [q for q in csv.DictReader(open('../run_24_26_z.csv')) if q['pair'] == '4x11,3x13@6,1']; ok = 0
for q in rows:
    t = tuple(tuple(map(int, x.split('.'))) for x in q['type'].split()); assert t in r; f = os.environ['WORK'] + '/h42.cnf'; enc42.write(f, *enc42.build(R, 6, 1, t)); ok += hashlib.sha256(open(f, 'rb').read()).hexdigest() == q['cnf_sha']
print('rows', len(rows), 'verdicts', dict(Counter(q['verdict'] for q in rows)), 'hashes reproduced', ok, 'distinct types', len({q['type'] for q in rows}))
