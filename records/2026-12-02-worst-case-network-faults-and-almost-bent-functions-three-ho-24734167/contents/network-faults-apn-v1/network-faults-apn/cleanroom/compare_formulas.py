"""Compare referee's physical T(q) sweep (recip_cuts.out) with the lab's closed formulas and published values."""
import json, math, csv

rows = [json.loads(l) for l in open('recip_cuts.out') if l.startswith('{')]
T = {r['q']: r['T'] for r in rows}

def pk(q):
    for p in range(2, q + 1):
        if q % p == 0:
            k = 0; r = q
            while r % p == 0:
                r //= p; k += 1
            return p, k

out = []
for q, t in sorted(T.items()):
    p, k = pk(q)
    s = math.isqrt(q)
    pred = None; fam = None
    if p == 2 and k % 2 == 0:
        kk = k // 2; pred = q // 2 - s - (1 if kk % 2 == 0 else 0); fam = 'binary square'
    elif p == 3:
        pred = 3 * math.ceil((q + 1 - 2 * math.sqrt(q)) / 6 - 1e-12) - 3; fam = '3^j'
    elif p >= 5 and k % 2 == 0:
        kk = k // 2   # q = p^(2kk)
        pred = (q - 3) // 2 - s - (2 if (p % 6 == 5 and kk % 2 == 0) else 0); fam = 'odd square'
    out.append(dict(q=q, T=t, family=fam, formula=pred, ok=(pred is None or pred == t)))

bad = [o for o in out if not o['ok']]
fams = {}
for o in out:
    if o['family']:
        fams.setdefault(o['family'], []).append(o['q'])
print(json.dumps(dict(formula_checked={f: len(v) for f, v in fams.items()}, mismatches=bad)))

# lab tables
lab = {}
for r in csv.DictReader(open('../data/lab/replay_cases.csv')):
    lab[int(r['q'])] = int(r['cut'])
for r in csv.DictReader(open('../data/lab/binary_results.csv')):
    lab[int(r['q'])] = int(r['threshold'])
lab.update({243: 105, 729: 336, 27: 6, 81: 30, 9: 0, 173: 72, 179: 75, 191: 81, 197: 84,
            125: 51, 343: 153, 361: 160})
cmp = [(q, T[q], v) for q, v in sorted(lab.items()) if q in T]
print(json.dumps(dict(lab_values_compared=len(cmp), disagreements=[c for c in cmp if c[1] != c[2]])))
devs = [(q, round(t - (q / 2 - math.sqrt(q)), 4)) for q, t in T.items() if q >= 13]
print(json.dumps(dict(q_ge_13=len(devs), min_dev=min(devs, key=lambda x: x[1]), max_dev=max(devs, key=lambda x: x[1]),
                      all_in_claimed_bound=all(-3.5 <= d < 5.5 for _, d in devs))))
