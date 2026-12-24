"""PBD(73,{3,4}) with 434 quadruples and 8 triples: develop 25 base blocks under two generators of a group of order 24 (SL(2,3)) and check every pair.
Standalone: no other file is used."""
from itertools import combinations
from collections import Counter
CYC = [[[2, 3, 4], [5, 7, 6], [8, 9, 10], [11, 13, 12], [14, 17, 20], [15, 18, 21], [16, 19, 22], [23, 29, 26], [24, 30, 27], [25, 31, 28], [32, 33, 34], [35, 37, 36], [38, 41, 44], [39, 42, 45], [40, 43, 46], [47, 53, 50], [48, 54, 51], [49, 55, 52], [56, 57, 58], [59, 62, 65], [60, 63, 66], [61, 64, 67], [69, 70, 71]],
       [[0, 2, 1, 5], [3, 4, 7, 6], [8, 14, 11, 23], [9, 15, 13, 25], [10, 16, 12, 24], [17, 22, 29, 27], [18, 20, 31, 26], [19, 21, 30, 28], [32, 38, 35, 47], [33, 39, 37, 49], [34, 40, 36, 48], [41, 46, 53, 51], [42, 44, 55, 50], [43, 45, 54, 52], [56, 59], [57, 60], [58, 61], [62, 67], [63, 65], [64, 66], [68, 69], [70, 71]]]
BASE = "0.1.68.72 0.2.7 0.8.52.58 0.11.17.36 0.15.39.67 0.16.41.59 0.23.53.63 0.24.40.70 0.25.34.48 8.9.27.71 8.11.60.72 8.12.26.53 8.17.40.45 8.20.36.64 8.21.54.63 8.22.37.67 8.49.55.66 32.33.49.60 32.35.38.47 32.36.41.70 32.42.51.72 56.57.62.64 56.60.65.70 56.63.67.69 56.66.68.71"
gens = []
for cy in CYC:
    g = list(range(73))
    for c in cy:
        for k in range(len(c)): g[c[k]] = c[(k + 1) % len(c)]
    assert sorted(g) == list(range(73)); gens.append(g)
B = {frozenset(map(int, b.split('.'))) for b in BASE.split()}; todo = list(B)
while todo:
    b = todo.pop()
    for g in gens:
        x = frozenset(g[i] for i in b)
        if x not in B: B.add(x); todo.append(x)
size = Counter(map(len, B)); pairs = Counter(p for b in B for p in combinations(sorted(b), 2))
T = [b for b in B if len(b) == 3]; S = sorted(set().union(*T))
ok = size == {4: 434, 3: 8} and set(pairs) == set(combinations(range(73), 2)) and set(pairs.values()) == {1}
print('blocks', dict(size), '| pairs covered', len(pairs), 'of', 73 * 72 // 2, '| each once:', set(pairs.values()) == {1}, '| points on triples', S)
print('PASS' if ok else 'FAIL')
