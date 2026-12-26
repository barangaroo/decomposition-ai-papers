#!/usr/bin/env python3
"""Does one line of (28,30)@101 depend on the open inputs? Compares required-edge table, root types and CNF hashes with all table values and with
the cells OPEN removed (then bounded only by deletion from the remaining ones). Usage: LINE=5 python3 inputs.py   (LINE = 0-based line of pairs_28_30_101.txt; tests root types and the CNFs of ad_28_30_101.csv
of that line, not the list of degree pairs of the cell)"""
import csv, hashlib, os, sys, json, subprocess
LINE = int(os.environ.get('LINE', 5))
OPEN = {(26, 29), (26, 30), (27, 27), (28, 28), (28, 29)}
def dump():
    import bounds
    from run_rooted import pairs, fmt, dimacs
    from rooted import types, build
    R, C = pairs(28, 30, 101)[LINE]; rq = bounds.table(28, 30, 101); rt = [list(x) for x in zip(*rq)]; o = {'req': rq}
    for side, A, B, q in (('row', R, C, rq), ('col', C, R, rt)):
        for D in sorted(set(A)):
            T = types(A, B, D, len(A), len(B), q); o['%s %d' % (side, D)] = [fmt(t) for t in T]
    o['cnf'] = {}
    for r in csv.DictReader(open('ad_28_30_101.csv')):
        if r['pair'] == str(LINE):
            A, B, q = (R, C, rq) if r['side'] == 'row' else (C, R, rt); ty = tuple((int(x.split(':')[0]), tuple(map(int, x.split(':')[1].split('.')))) for x in r['type'].split())
            o['cnf'][r['side'] + r['D'] + ' ' + r['type']] = (hashlib.sha256(dimacs(*build(A, B, int(r['D']), ty, q, blk=True)).encode()).hexdigest(), r['cnf_sha'])
    print(json.dumps(o))
if __name__ == '__main__':
    if 'dump' in sys.argv: dump(); sys.exit()
    import bounds
    with open('bounds_without_open.csv', 'w') as f:
        f.write('m,n,ex_at_most\n'); [f.write('%d,%d,%d\n' % (a, b, v)) for (a, b), v in sorted(bounds.T.items()) if (a, b) not in OPEN and (a, b) != (28, 30) and a <= 28]
    run = lambda env: json.loads(subprocess.run([sys.executable, 'inputs.py', 'dump'], env=dict(os.environ, **env), capture_output=True, text=True, check=True).stdout)
    a, b = run({}), run({'G8BOUNDS': 'bounds_without_open.csv'})
    print('req entries that change (rows deleted, columns deleted): ', [(i, j, x, y) for i, (p, q) in enumerate(zip(a['req'], b['req'])) for j, (x, y) in enumerate(zip(p, q)) if x != y])
    for k in a:
        if k not in ('req', 'cnf'): print(k, 'types', len(a[k]), len(b[k]), 'extra without open inputs:', sorted(set(b[k]) - set(a[k])))
    same = {k: (a['cnf'][k][0] == a['cnf'][k][1], a['cnf'][k][0] == b['cnf'][k][0]) for k in a['cnf']}
    print('CNFs', len(same), 'match ledger', sum(x for x, _ in same.values()), 'unchanged without open inputs', sum(y for _, y in same.values()), [k for k, v in same.items() if not v[1]][:5])
