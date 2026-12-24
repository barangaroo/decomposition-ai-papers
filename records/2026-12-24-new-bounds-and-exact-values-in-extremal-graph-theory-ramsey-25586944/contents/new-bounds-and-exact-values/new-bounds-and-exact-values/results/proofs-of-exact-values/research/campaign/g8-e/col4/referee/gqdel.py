"""Dense instances: GQ(4,2) minus points so that every line keeps 3 or 4 points (all degrees 3); W(3) minus a partial ovoid, then minus random disjoint-ish lines (degrees 3,4)."""
import random, sys, lv, planted
from collections import Counter
rnd = random.Random(3); C = planted.C
def cut(M, L, lo, hi):
    """delete random points while every line loses at most hi; accept when every line lost at least lo"""
    while True:
        k = set(); p = list(range(M)); rnd.shuffle(p)
        for v in p:
            if all(len(k & set(l)) < hi for l in L if v in l) and rnd.random() < .9: k.add(v)
        if all(len(k & set(l)) >= lo for l in L): return k
for i in range(24):
    if i % 2: M, L = planted.gq42(); k = cut(M, L, 1, 2); nm = 'GQ42del'; L = [set(l) - k for l in L]
    else:
        M, L = planted.w3(); k = cut(M, L, 0, 1); nm = 'W3del'; L = [set(l) - k for l in L]; rnd.shuffle(L); used = set(); keep = []
        for l in L:
            if not (l & used) and rnd.random() < .8: used |= l
            else: keep.append(l)
        L = keep
    M, L = planted.clean(M, L)
    if L: planted.test(nm, M, L, rnd, 3, 0, 1); print(nm, M, 'points', sorted(Counter(map(len, L)).items()), sorted(Counter(Counter(v for l in L for v in l).values()).items()), dict(C), flush=True)
