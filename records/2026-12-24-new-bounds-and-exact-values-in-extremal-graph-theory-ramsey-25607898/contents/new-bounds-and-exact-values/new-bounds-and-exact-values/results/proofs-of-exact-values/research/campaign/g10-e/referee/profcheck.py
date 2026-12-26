"""profcheck.py SECONDS: enc2.profiles against own enumeration: every excluded size multiset must admit NO integer vector w
(first `big` entries >= big-1, sum W, 0<=w<=m-1) with sum w^2 <= m^2-m-W+Q (the ball identity with u >= 0)."""
import sys, time, random; sys.dont_write_bytecode = True; sys.path.insert(0, '..')
import enc2
def parts(n, tot, lo, hi):
    if n == 0:
        if tot == 0: yield ()
        return
    for k in range(lo, min(hi, tot // n) + 1):
        for r in parts(n - 1, tot - k, k, hi): yield (k,) + r
def feasible(m, W, big, cap):
    best = {0: 0}
    for i in range(m):
        nb = {}
        for s, v in best.items():
            for w in range(big - 1 if i < big else 0, min(m - 1, W - s) + 1):
                t = v + w * w
                if t <= cap and nb.get(s + w, cap + 1) > t: nb[s + w] = t
        best = nb
    return W in best
rng = random.Random(3); t0 = time.time(); n1 = n2 = bad = ex = 0
while time.time() - t0 < float(sys.argv[1]):
    m, n, lo = rng.randint(3, 11), rng.randint(3, 12), rng.randint(0, 2); E = max(1, lo * n) + rng.randint(0, 12)
    a = enc2.profiles(m, n, E, lo); keys = {tuple(sorted(x.items())) for x in a}; n1 += 1; bad += len(keys) != len(a)
    for p in parts(n, E, lo, m):
        d = {}
        for k in p: d[k] = d.get(k, 0) + 1
        n2 += 1
        if tuple(sorted(d.items())) in keys: continue
        ex += 1; W = sum(k * (k - 1) for k in p); Q = sum(k * (k - 1) ** 2 for k in p)
        if feasible(m, W, max(p), m * m - m - W + Q): bad += 1; print("UNJUSTIFIED", m, n, E, d)
print("lists", n1, "profiles", n2, "excluded", ex, "unjustified", bad)
