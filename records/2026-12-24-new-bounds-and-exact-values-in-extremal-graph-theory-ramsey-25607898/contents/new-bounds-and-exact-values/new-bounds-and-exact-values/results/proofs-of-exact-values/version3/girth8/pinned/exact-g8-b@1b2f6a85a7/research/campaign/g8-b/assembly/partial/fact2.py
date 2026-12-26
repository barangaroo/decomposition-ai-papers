"""For pairs 0-3 of (26,29)@94: remove, by exact integer Farkas steps from the cake_lpr rows of ad_26_29_94.csv, every type of the size-2 column in which a row has degree 3."""
import csv, json, sys, time, nbhd_lp as L
from run_rooted import pairs, fmt
m, n, e = 26, 29, 94; line = int(sys.argv[1]); R, C = pairs(m, n, e)[line]; V, K, h, A = L.model(R, C, m, n, e); nm = {(('row', 'col')[v[0]], v[1], fmt(v[2])): i for i, v in enumerate(V) if v[0] != 'slack'}
zero = {nm[r['side'], int(r['D']), r['type']] for r in csv.DictReader(open('ad_26_29_94.csv')) if int(r['pair']) == line and r['verdict'] == 's VERIFIED UNSAT'}; nz = len(zero)
T2 = [i for i, v in enumerate(V) if v[0] == 1 and v[1] == 2]; bad = lambda i: any(k == 3 for k, _ in V[i][2]); steps = []; t0 = time.time()
def sweep(I):
    c = 0
    for i in I:
        if i in zero: continue
        y = L.farkas(V, K, h - A[:, [i]].toarray().ravel(), A, zero)
        if y is not None: s, D, ty = V[i]; steps.append([('row', 'col')[s], D, fmt(ty), [[list(a), b] for a, b in zip(K, y) if b]]); zero.add(i); c += 1
    return c
oth = [i for i, v in enumerate(V) if v[0] != 'slack' and i not in T2]
while True:
    a = sweep(T2); left = [i for i in T2 if i not in zero]; print(line, 'size-2 types left', len(left), 'with a degree-3 row', sum(map(bad, left)), 'steps', len(steps), '%.0fs' % (time.time() - t0), flush=True)
    if not any(map(bad, left)) or time.time() - t0 > 240: break
    b = sweep(oth)
    if a + b == 0: break
json.dump(dict(pair=line, R=R, C=C, steps=steps), open('fact2_%d.json' % line, 'w')); print('FACT', line, not any(map(bad, left)), 'ledger rows', nz, [fmt(V[i][2]) for i in left])
