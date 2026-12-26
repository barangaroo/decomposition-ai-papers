"""fact2_lp.py PAIR : second proof, by integer Farkas steps, that no row of degree 3 lies on the size-2 column (pairs 0-3 of (26,29)@94).
assemble.py does not use it: there the reason is Lemma D0.  Run from g8-b/ with ZAR and COL4 set as for assemble.py.  Exit code 0 if the proof is correct."""
import csv, gzip, json, os, sys
q = int(sys.argv[1]); sys.argv = ['x', '26', '29', '94', 'assembly/26_29', 'assembly/routes_26_29.json', '--jobs', '1']; sys.path.insert(0, 'assembly')
from assemble import *
import assemble; dead = assemble.dead
for i, r in enumerate(csv.DictReader(open('%s/ad_%s.csv' % (D, t)))):
    k = (r['side'], int(r['D']), r['type'])
    if r['verdict'] == 's VERIFIED UNSAT' and hexok(r['cnf_sha']) and hexok(r['proof_sha']) and k not in dead[int(r['pair'])]: dead[int(r['pair'])][k] = (r['cnf_sha'], r.get('opt') or '', i)
def fact2(R, C):
    """LP fact: no row of degree 3 lies on the size-2 column.  DATADIR/fact2_<pair>.json.gz holds integer Farkas steps; each is re-checked here (own arithmetic, zar's LP model):
    a type t gets count 0 if y.A >= 0 on every column that is still alive and y.h < y.A[t].  Alive = not in the ledger with a verified row and not removed by an earlier step."""
    import nbhd_lp
    for f in sorted(os.listdir(D)):
        if not f.startswith('fact2_'): continue
        d = json.load(gzip.open(D + '/' + f, 'rt'))
        if sorted(d['R']) != sorted(R) or sorted(d['C']) != sorted(C): continue
        V, K, h, M = nbhd_lp.model(d['R'], d['C'], m, n, e); M = M.tocsc(); side = ('row', 'col'); nmv = lambda v: (side[v[0]], v[1], run_rooted.fmt(v[2])); ix = {nmv(v): i for i, v in enumerate(V) if v[0] != 'slack'}
        colm = [list(zip(map(int, M.indices[M.indptr[i]:M.indptr[i + 1]]), map(int, M.data[M.indptr[i]:M.indptr[i + 1]]))) for i in range(len(V))]; H = [int(x) for x in h]; pos = {k: i for i, k in enumerate(K)}
        P0 = run_rooted.pairs(m, n, e)[d['pair']]
        if sorted(P0[0]) != sorted(R) or sorted(P0[1]) != sorted(C): return False, 'fact2: pair number does not match'
        led = dead[d['pair']]; gone = {ix[q] for q in led if q in ix}; used = set()
        for s, deg, ty, y in d['steps']:
            Y = {pos[audit.tup(k)]: v for k, v in y}; t = ix[s, deg, ty]
            if not all(type(v) is int for v in Y.values()): return False, 'fact2: not integer'
            dot = lambda i: sum(Y.get(a, 0) * b for a, b in colm[i])
            if sum(v * H[a] for a, v in Y.items()) >= dot(t): return False, 'fact2: step proves nothing'
            for i in range(len(V)):
                if dot(i) < 0:
                    if i not in gone: return False, 'fact2: negative live column'
                    used.add(i)
            gone.add(t)
        left = [v for i, v in enumerate(V) if v[0] == 1 and v[1] == 2 and i not in gone]
        if any(k == 3 for v in left for k, _ in v[2]): return False, 'fact2: a type with a degree-3 row is left'
        names = {nmv(V[i]): V[i] for i in range(len(V)) if V[i][0] != 'slack'}; rows = {nmv(V[i]) for i in used if nmv(V[i]) in led} | {q for q in led if q[0] == 'col' and q[1] == 2}
        err, seen = audit.verify_rows(m, n, e, tuple(d['R']), tuple(d['C']), names, led, rows)
        return not err, 'fact2 pair %d: %d steps, %d ledger rows re-checked, %d size-2 types left%s' % (d['pair'], len(d['steps']), len(seen), len(left), '; ' + err if err else '')
    return False, 'fact2: no file for this pair'
p = run_rooted.pairs(m, n, e)[q]; ok, s = fact2(list(p[0]), list(p[1])); print(ok, s); sys.exit(not ok)
