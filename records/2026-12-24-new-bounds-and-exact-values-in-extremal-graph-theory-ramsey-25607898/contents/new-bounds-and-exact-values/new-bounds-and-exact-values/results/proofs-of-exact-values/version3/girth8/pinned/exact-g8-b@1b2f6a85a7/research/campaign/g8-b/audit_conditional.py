#!/usr/bin/env python3
"""Build and audit conditional/conditional.csv (SAT implications) and conditional/deletions.csv (deletion steps).
For each cell of conditional/cells.txt: re-enumerate the degree-sequence pairs with a second partition generator (the filters
F1-F3 are those of pairs.py), require each to be 's VERIFIED UNSAT', regenerate each CNF and compare its sha256, and recompute
colmin and rowmin from the `assumes` bounds.
Then trace every input down through deletion steps, checking each, until reaching a SAT step (of this or another
thread; owner not checked) or a row with n <= 2.  --nohash skips CNF regeneration; --cells=a,b/a,b restricts to some cells."""
import csv, hashlib, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from audit_parts import parts
import pairs, ball
from run_plan import load, job, C, HERE
U, P = load(); fails = 0; W = []; need = set()
sel = [x[8:] for x in sys.argv if x.startswith('--cells=')]   # e.g. --cells=20,21/20,22 audits and lists only these
cells = [tuple(map(int, s.split(','))) for s in (sel[0].split('/') if sel else open(C + '/cells.txt').read().split())]
def sha(m, n, key, tmp):
    k = key.split('|'); D, R = k[:2]; f = os.path.join(tmp, '%d_%d_%s.cnf' % (m, n, key.replace(',', '_').replace('|', '_')))
    if len(k) == 2: subprocess.run([sys.executable, HERE + '/encode_loc.py', str(m), str(n), D, f, '--rows', R], check=True)
    else: subprocess.run([sys.executable, HERE + '/ball.py', 'cnf', str(m), str(n), D, R, k[2], k[3], f], check=True)
    h = hashlib.sha256(open(f, 'rb').read()).hexdigest(); os.remove(f); return h
def seqs2(n, e, lo, hi): return [[lo + (p[i] if i < len(p) else 0) for i in range(n)] for p in parts(e - lo * n, hi - lo, n)]
def expand(s): return tuple(int(q.split('x')[0]) for q in s.split(',') for _ in range(int(q.split('x')[1])))
with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(4) as ex:
    for a, b in cells:
        m, n, e, cm, rm, c, r = job(a, b, U, P); inputs = sorted(pairs.f3_inputs(m, n, U)); assert c in inputs and r in inputs; need |= set(inputs)
        path = C + '/pairs_%d_%d_%d.csv' % (m, n, e); R = {}
        for x in csv.DictReader(open(path)):
            if x['verdict'] == 's VERIFIED UNSAT': R[tuple(map(expand, x['type'].split('|')))] = x
        F = pairs.f3_table(m, n, e, U); Rs = seqs2(m, e, rm, n)
        want = {(tuple(D), tuple(Q)) for D in seqs2(n, e, cm, m) for Q in Rs
                if pairs.f3(Q, D, F) and pairs.f1(Q, D) and pairs.f1(D, Q) and pairs.f2(Q, D, e)}
        use = [R[k] for k in sorted(want & set(R))]; B = {}; nb = 0; bp = path.replace('/pairs_', '/balls_'); badh = 0
        if os.path.exists(bp):       # (D,R) -> root -> {idx: row}; complete iff the indices are exactly those of ball.types
            for x in csv.DictReader(open(bp)):
                if x['verdict'] == 's VERIFIED UNSAT':
                    ds, rs, root, i, N = x['type'].split('|'); B.setdefault((expand(ds), expand(rs)), {}).setdefault(root, {})[int(i)] = x
        for k in sorted(want - set(R)):
            for root, S in B.get(k, {}).items():
                if set(S) == set(range(len(ball.types(list(k[0]), list(k[1]), root)[0]))): R[k] = None; use += S.values(); nb += 1; break
        miss = sorted(want - set(R))
        if '--nohash' not in sys.argv: badh = sum(h != x['cnf_sha'] for x, h in zip(use, ex.map(lambda x: sha(m, n, x['type'], tmp), use)))
        ok = not miss and not badh; fails += not ok
        if not ok: print('(%d,%d): missing %d, hash mismatches %d' % (a, b, len(miss), badh))
        v = ('s VERIFIED UNSAT' if want else 'NO PAIR SURVIVES F1-F3') if ok else 'INCOMPLETE %d of %d pairs missing' % (len(miss), len(want))
        W.append(['g8', a, b, e - 1, ' & '.join('ex(%d;%d)<=%d' % (y + (U[y],)) for y in inputs), hashlib.sha256(open(path, 'rb').read()).hexdigest(), 'per-pair',
                  sum(int(x['proof_bytes']) for x in use), v, '%.1f' % sum(float(x['seconds']) for x in use),
                  '%d pairs: encode_loc.py %d %d D --rows R for every D|R in %s; e=%d colmin=%d rowmin=%d%s' % (len(want), m, n, os.path.basename(path), e, cm, rm,
                    '; %d of the pairs by ball types (ball.py), listed in %s' % (nb, os.path.basename(bp)) if nb else '')])
        print('(%d,%d)<=%d %s, %d pairs, slowest %.1f s, %d split into balls' % (a, b, e - 1, 'OK' if ok else 'INCOMPLETE', len(want), max([float(x['seconds']) for x in use], default=0), nb), flush=True)
csv.writer(o := open(C + '/conditional.csv', 'w'), lineterminator='\n').writerows([['family', 'm', 'n', 'bound', 'assumes', 'cnf_sha', 'proof_sha', 'proof_bytes', 'verdict', 'seconds', 'encode_args']] + W); o.close()
seen = {}; stack = sorted(need)
while stack:
    a, b = x = stack.pop()
    if x in seen or a <= 2: continue
    if P[x]: seen[x] = None; continue          # a SAT step of the plan
    good = []
    for (c, size) in (((min(a, b - 1), max(a, b - 1)), b), ((a - 1, b), a)):   # delete a vertex of min degree on side `size`
        if c in U and (U[x] + 1) - (U[x] + 1) // size > U[c]: good.append((c, size))
    if not good: print('NO DELETION STEP FOR', x); fails += 1; continue
    good.sort(key=lambda g: g[0] not in seen); seen[x] = good[0]; stack.append(good[0][0])
with open(C + '/deletions.csv', 'w') as f:
    f.write('m,n,bound,from_m,from_n,from_bound,argument\n')
    for x, g in sorted(seen.items(), key=lambda t: (sum(t[0]), t[0])):
        if g: f.write('%d,%d,%d,%d,%d,%d,%d edges: a vertex on the %d-side has degree <= %d\n' % (x + (U[x],) + g[0] + (U[g[0]], U[x] + 1, g[1], (U[x] + 1) // g[1])))
mine = set(cells); other = sorted(x for x, g in seen.items() if g is None and x not in mine)
open(C + '/external_inputs.txt', 'w').write('SAT steps of the plan these results rest on that are not in conditional.csv:\n' + '\n'.join('ex(%d,%d)<=%d' % (x + (U[x],)) for x in other) + '\n')
print('deletion steps', sum(g is not None for g in seen.values()), '; external SAT inputs', len(other)); print('ALL OK' if not fails else 'NOT COMPLETE: %d' % fails); sys.exit(bool(fails))
