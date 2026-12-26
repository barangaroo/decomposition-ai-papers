"""Lemma D8, own count.  Run in g8-e/col4: PYTHONPATH=. python3 .../refereeU_d8.py
For a lone root r of largest score B (no meeting line has score B): maximise the total excess of H over all choices of line excesses allowed by the bounds, and compare with 92-78 = 14."""
import sys
sys.argv = ['x', 'x', '1', '1']; import runV
v = []; n = 0
for P, r, rd in runV.allcases():
    sets = [set(s) for s in P]; lines = range(8); lone = lambda l: not any(l in s for s in sets)
    f = {l: sum(len(s - {l}) for s in sets if l in s) for l in lines}; n += 1; claimed = runV.void((P, r, rd))
    if not lone(r): assert not claimed; continue
    B = sum(2 * (d - 3) for d in rd); assert f[r] == 0
    pts = {('p', i) for i in range(len(sets))} | {('q', l, j) for l in lines for j in range(4 - sum(l in s for s in sets))}; free = 26 - len(pts); assert free >= 0       # points on size-4 lines, one by one
    best = sum(d - 3 for d in rd) + 2 * free
    for l in lines:
        if l != r: best += max(x for x in range(0, 9) if f[l] + 2 * x <= (B if lone(l) else B - 1))
    own = best < 14; assert own == claimed, (P, r, rd, best); v.append((runV.name((P, r, rd)), best, own))
print(n, 'cases'); print(*v, sep='\n'); print('void', sum(x[2] for x in v), 'all equal to runV.void')
