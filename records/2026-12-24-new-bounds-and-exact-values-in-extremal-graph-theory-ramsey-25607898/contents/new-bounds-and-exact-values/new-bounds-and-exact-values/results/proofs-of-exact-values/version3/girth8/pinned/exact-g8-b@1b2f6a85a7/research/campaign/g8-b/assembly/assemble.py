#!/usr/bin/env python3
"""One-command check of a girth-8 cell whose degree pairs are closed by zar's certificates and, for the rest, by complete case splits of g8-e.
Usage: ZAR=<g8-hard at claude/exact-zar 516ea7f> COL4=<g8-e/col4> [WORK=scratch] assemble.py m n e DATADIR routes.json [--jobs J] [--nohash]
1. All degree pairs are enumerated by zar's audit.all_pairs with the bounds of DATADIR/assumes_m_n.csv.
2. Every certificate in DATADIR (pairfar_*, farkas_* with ad_*, caps_*, rcaps_*) is re-checked by zar's audit.chk, CNF hashes of root types included.
3. Each remaining pair must be claimed by a route of routes.json: {"kind": "U"|"C", "cell": ..., "csv": [files], "referee": text}.
   fits() checks here, independently of g8-e's code, that the route's statement covers the pair (columns, number of edges, row degrees).
   All CSV files of a route are merged (a case counts if some row has the verdict 's VERIFIED UNSAT' and two sha256 values; two runs must agree on the CNF
   hash), and runU.py / runC.py --check must report ALL OK: it lists the cases again and regenerates every CNF.
A route with "only": "no2" needs fact2() for each pair and then only the cases without a root point of degree 2.
LRAT proofs were checked by cake_lpr when made; they are not kept and not re-run.  The proofs of the splits (PROOF4, PROOF5) are not checked here: see "referee"."""
import csv, gzip, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from collections import Counter, defaultdict
from multiprocessing import Pool
os.environ['HERE'] = os.path.dirname(os.path.abspath(__file__))
A = [x for x in sys.argv[1:] if not x.startswith('--')]; m, n, e = map(int, A[:3]); D, RT = map(os.path.abspath, A[3:5]); t = '%d_%d_%d' % (m, n, e)
JOBS = int(sys.argv[sys.argv.index('--jobs') + 1]) if '--jobs' in sys.argv else 2
if '--jobs' in sys.argv: A = [x for x in A if x != str(JOBS) or A.index(x) < 5]
os.environ['G8BOUNDS'] = '%s/assumes_%d_%d.csv' % (D, m, n); sys.path.insert(0, os.environ['ZAR']); import audit, bounds
_w = tempfile.TemporaryDirectory(dir=os.environ.get('WORK')); W = _w.name      # working copy, .gz files unpacked: audit.py reads caps, rcaps and pairs from here
for f in os.listdir(D):
    if t in f and not f.startswith('coverage'):
        if f.endswith('.gz'): open(W + '/' + f[:-3], 'wb').write(gzip.open(D + '/' + f).read())
        else: shutil.copy(D + '/' + f, W)
audit.H = W; import run_rooted; run_rooted.HERE = W
nm = lambda s: ','.join('%dx%d' % (d, c) for d, c in sorted(Counter(s).items(), reverse=True)); HEX = re.compile('[0-9a-f]{64}'); EMPTY = hashlib.sha256(b'').hexdigest()
hexok = lambda x: bool(HEX.fullmatch(x or '')) and x != EMPTY      # a real sha256, not that of an empty file
def load(f):
    p = '%s/%s_%s.jsonl' % (D, f, t); o = gzip.open(p + '.gz', 'rt') if os.path.exists(p + '.gz') else open(p) if os.path.exists(p) else []
    return [json.loads(l) for l in o]
def fits(r, R, C):
    """does the statement of route r exclude a graph with row degrees R, column degrees C and e edges?"""
    if r['kind'] == 'C':                                       # PAIR@y: exactly these row degrees, columns of size 3 and y of size 4
        a, y = r['cell'].split('@'); return a == nm(R) and set(C) <= {3, 4} and C.count(4) == int(y) and min(R) >= 3
    M, y, E, top5, mark, smin = map(int, (r['cell'] + ',0').split(',')[:6])
    if not (len(R) == M and sum(C) == sum(R) == E + 2 * mark and C.count(4) == y and C.count(2) == mark and set(C) <= {2, 3, 4}): return False
    if not (min(R) >= 3 and max(R) <= 5 and R.count(5) <= top5): return False
    return smin <= -(-2 * (4 * y - R.count(3)) // y)           # some size-4 column has at least the average score
def fact2(R, C):
    """No row of degree 3 lies on the size-2 column (PROOF5, Lemma D0): deleting that column and such a row removes 2 + 3 - 1 = 4 edges and leaves e - 4 on (m-1, n-1), more than the bound allows."""
    b = bounds.u(m - 1, n - 1); ok = C.count(2) == 1 and min(R) >= 3 and e - 4 > b; return ok, 'no row of degree 3 on the size-2 column: %d - 4 %s %d >= ex(%d,%d)' % (e, '>' if e - 4 > b else '<=', b, m - 1, n - 1)
NO2 = '''
import json, sys; cell, jobs = sys.argv[1], int(sys.argv[2]); have, W = json.load(sys.stdin); sys.argv = ['runU.py', 'none', '1', '1', cell]
import runU, confU
from concurrent.futures import ProcessPoolExecutor
M, y, E, t5, mark, smin = map(int, (cell + ',0').split(',')[:6]); assert mark == 1
C = confU.cases(M, y, mark=True, smin=smin); N = [c for c in C if 2 not in c[2]]; closed = set()
for k, f in W:                                                 # Lemmas D6 (k = w, runW.py) and D7 (k = v, runV.py): patterns closed completely with another root need no case here
    q = __import__({'w': 'runW', 'v': 'runV'}[k]); assert q.cell == cell; w, s = q.complete(f, jobs); print(s); closed |= w
N = [c for c in N if runU.name(c).split(' |')[0] not in closed]; T = [c for c in N if runU.name(c) in have]
with ProcessPoolExecutor(jobs) as p: k = sum(h == have[runU.name(c)] for c, h in zip(T, p.map(runU.sha, T, chunksize=8)))
print(cell, '%d cases, %d patterns closed by Lemma D6/D7, %d cases needed, %d verified, hashes %d' % (len(C), len(closed), len(N), len(T), k), 'ALL OK' if k == len(N) else 'INCOMPLETE'); sys.exit(k != len(N))
'''
def route(r):
    """merge the CSV files, run the --check of g8-e; returns (ok, text)"""
    key = 'case' if r['kind'] == 'U' else 'conf'; cell = 'cell' if r['kind'] == 'U' else 'pair'; G = {}; runs = Counter()
    for f in map(os.path.expandvars, r['csv']):
        if not os.path.exists(f): return False, 'missing ' + f
        for x in csv.DictReader(open(f)):
            if x[cell] != r['cell']: continue
            if x['verdict'].strip().upper().startswith('SAT'): return False, 'a case is recorded as SAT: ' + x[key]
            if x['verdict'] != 's VERIFIED UNSAT' or not (hexok(x['cnf_sha']) and hexok(x['proof_sha'])): continue
            if x[key] in G and G[x[key]]['cnf_sha'] != x['cnf_sha']: return False, 'two CNF hashes for ' + x[key]
            G[x[key]] = x; runs[x[key]] += 1
    if not G: return False, 'no verified case'
    if '--nohash' in sys.argv: return False, '%d cases verified (not checked)' % len(G)
    if r.get('only') == 'no2':
        # only the cases without a root point of degree 2 are needed: such a point would be a row of degree 3 on the size-2 column, excluded by fact2 for every pair of the route.
        # The case list is g8-e's confU.cases, the CNFs are g8-e's encU; every hash is regenerated here.
        q = subprocess.run([sys.executable, '-c', NO2, r['cell'], str(JOBS)], input=json.dumps([{k: v['cnf_sha'] for k, v in G.items()}, [(k, f) for k in 'wv' for f in map(os.path.expandvars, r.get(k, [])) if os.path.exists(f)]]), cwd=os.environ['COL4'], capture_output=True, text=True, env=dict(os.environ))
        s = (q.stdout.strip().splitlines() or [q.stderr[-200:]])[-1]; print('\n'.join('  ' + l for l in q.stdout.strip().splitlines()[:-1])); machines(r, G, lambda k: '2' not in k.split('|')[-1]); machines_other(r); return q.returncode == 0 and s.endswith('ALL OK'), s + '; cases with two runs: %d' % sum(v > 1 for v in runs.values())
    machines(r, G)
    with tempfile.TemporaryDirectory(dir=os.environ.get('WORK')) as tmp:
        p = tmp + '/merged.csv'
        with open(p, 'w') as o: w = csv.DictWriter(o, list(next(iter(G.values())))); w.writeheader(); w.writerows(G.values())
        q = subprocess.run([sys.executable, 'runU.py' if r['kind'] == 'U' else 'runC.py', p, '--check', r['cell']], cwd=os.environ['COL4'], capture_output=True, text=True, env=dict(os.environ, WORK=tmp, JOBS=str(JOBS)))
    s = (q.stdout.strip().splitlines() or [q.stderr[-200:]])[-1]; sat = re.search(r'SAT rows (\d+)', s); return q.returncode == 0 and bool(re.search(r'\bALL OK\b', s)) and (not sat or sat.group(1) == '0'), s + '; cases with two runs: %d' % sum(v > 1 for v in runs.values())
def machines(r, G, needed=lambda k: True):
    """option --runs: for each needed case count the ledgers (one per machine) that verified it with the same CNF hash; the cases with only one go to WORK/runs_<cell>.txt"""
    if '--runs' not in sys.argv: return
    key = 'case' if r['kind'] == 'U' else 'conf'; cell = 'cell' if r['kind'] == 'U' else 'pair'; W = defaultdict(set)
    for f in map(os.path.expandvars, r['csv']):
        for x in csv.DictReader(open(f)):
            if x[cell] in (r['cell'], r['cell'] + ',V' if 'label' in r else r['cell']) and x['verdict'] == 's VERIFIED UNSAT' and hexok(x['cnf_sha']) and hexok(x['proof_sha']) and x[key] in G and x['cnf_sha'] == G[x[key]]['cnf_sha']: W[x[key]].add(os.path.basename(f))
    N = {k: v for k, v in W.items() if needed(k)}; one = sorted(k for k, v in N.items() if len(v) == 1); p = '%s/runs_%s.txt' % (os.environ.get('WORK', D), re.sub(r'\W+', '_', r['cell'] + r.get('label', '')))
    open(p, 'w').writelines('%s\t%s\n' % (k, *N[k]) for k in one); print('  machines per case, equal CNF hash:', dict(sorted(Counter(len(v) for v in N.values()).items())), '; with only one:', len(one), 'listed in', p)
def machines_other(r):
    """the same count for the ledgers of runW.py and runV.py.  Their rows have the case names of U rows but other CNFs: they are compared only among themselves and never enter G."""
    for k in 'wv':
        F = [f for f in map(os.path.expandvars, r.get(k, [])) if os.path.exists(f)]; H = {}
        for f in F:
            for x in csv.DictReader(open(f)):
                if x['cell'] in (r['cell'], r['cell'] + ',V') and x['verdict'] == 's VERIFIED UNSAT': H.setdefault(x['case'], x)
        if F: print('  label', k.upper()); machines({'kind': 'U', 'cell': r['cell'], 'csv': F, 'label': k}, H)
dead = defaultdict(dict)
if __name__ == '__main__':
    for i, r in enumerate(csv.DictReader(open('%s/ad_%s.csv' % (D, t)))):
        q = (r['side'], int(r['D']), r['type'])
        if r['verdict'] == 's VERIFIED UNSAT' and hexok(r['cnf_sha']) and hexok(r['proof_sha']) and q not in dead[int(r['pair'])]: dead[int(r['pair'])][q] = (r['cnf_sha'], r.get('opt') or '', i)
if __name__ == '__main__':
    J = [(m, n, e, tuple(z[0]), tuple(z[1]), z[2], {}, [], z[3] if len(z) > 3 else 'nbhd') for z in load('pairfar')]; nl = len(J)
    J += [(m, n, e, tuple(d['R']), tuple(d['C']), d['y'], dead[d['pair']], d.get('steps', []), 'nbhd') for d in load('farkas')]
    with Pool(JOBS) as p: Z = p.map(audit.chk, J, chunksize=8)
    bad = [z for z in Z if z[2] != 'ok']; T = {(z[0], z[1]): 'LP certificate' if i < nl else 'certificate, %d SAT root types' % z[3] for i, z in enumerate(Z) if z[2] == 'ok'}
    P = audit.all_pairs(m, n, e); left = [p for p in P if p not in T]; res = {}
    for r in json.load(open(RT)):
        hit = [p for p in left if p not in res and fits(r, list(p[0]), list(p[1]))]
        if not hit: print('route %s %s: covers no open pair' % (r['kind'], r['cell'])); continue
        if r.get('only') == 'no2':
            F = [(p, fact2(p[0], p[1])) for p in hit]; [print('  ', nm(p[0]), '|', nm(p[1]), f[1]) for p, f in F]; hit = [p for p, f in F if f[0]]
            if not hit: continue
        ok, s = route(r); print('route %s %s: %s [%s]' % (r['kind'], r['cell'], s, r['referee']), flush=True)
        for p in hit:
            if ok: res[p] = 'case split %s %s; referee: %s' % (r['kind'], r['cell'], r['referee'])
    with open('%s/coverage_%s.csv' % (D, t), 'w') as o:
        o.write('rows,columns,route\n'); [o.write('"%s","%s","%s"\n' % (nm(p[0]), nm(p[1]), T.get(p) or res.get(p) or 'OPEN')) for p in sorted(P)]
    op = [p for p in left if p not in res]
    print('(%d,%d) e=%d: %d degree pairs; %d LP certificates, %d with SAT root types, %d by case splits, %d OPEN; %d bad certificates; %d input bounds' % (m, n, e, len(P), sum(T.get(p) == 'LP certificate' for p in P), sum(T.get(p, '').startswith('cert') for p in P), len(res), len(op), len(bad), len(bounds.core(m, n))))
    for z in bad[:5]: print('  BAD', nm(z[0]), nm(z[1]), z[2])
    for p in op: print('  OPEN', nm(p[0]), '|', nm(p[1]))
    print('ASSEMBLY PASS' if not op and not bad else 'ASSEMBLY INCOMPLETE'); sys.exit(bool(op or bad))
