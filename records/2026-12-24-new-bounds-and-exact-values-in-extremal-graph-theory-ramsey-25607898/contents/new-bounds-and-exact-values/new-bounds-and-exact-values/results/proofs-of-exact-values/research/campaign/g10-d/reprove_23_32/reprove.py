#!/usr/bin/env python3
"""Second solve of the SAT parts of ex(23,32) <= 75 (claude/exact-g10-a 3f81211, combo_23_32/), on another machine.
reprove.py COMBODIR THEORYDIR WORK JOBS     THEORYDIR: g10-theory at f09e3b9 with imp_23_32/ and enc compiled
Regenerates every CNF, solves it with the same CaDiCaL options, streams the LRAT proof through sha256 into cake_lpr, and compares CNF hash,
proof hash and size with the source ledger. ok = CNF equal and cake_lpr says exactly 's VERIFIED UNSAT'. Resumable; writes roots.csv and cubes.csv."""
import csv, json, os, sys, hashlib
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE+'/..')
from pipe import solve_check, sha
CO, TH, WD, NJ = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4])
V = 's VERIFIED UNSAT'; HEAD = 'item,after,cnf_equal,proof_equal,verdict,cnf_sha,proof_sha,proof_bytes,seconds,source_seconds'.split(',')
G = {}


def go(kind, item, after, f, src):
    c = sha(f); st, ps, nb, t = solve_check(f, 40000, ('--unsat',), heap=1500 if src[3] < 300 else 2500); os.remove(f)
    return kind, [item, after, c == src[0], ps == src[1] and nb == src[2], st, c, ps, nb, t, src[3]]


def root(r):
    f = '%s/r%d.cnf' % (WD, os.getpid()); L = G['live'][r['after']]
    open(f, 'wb').write(G['local'].encode(G['cell'].spec(r['config'], L)))
    return go('roots', r['config'], r['after'], f, (r['cnf_sha'], r['proof_sha'], r['proof_bytes'], r['seconds']))


def cube(a):
    i, d, src = a; h = G['henc']; f = '%s/q%d.cnf' % (WD, os.getpid()); P = (3,)*12
    h.build(23, 32, P, h.parse(','.join(map(str, P)), d)[1])[0].write(f)
    return go('cubes', i, '', f, src)


def job(a): return (root if a[0] == 'r' else cube)(a[1])


def main():
    done = {}
    for k in ('roots', 'cubes'):
        p = '%s/%s.csv' % (HERE, k)
        if not os.path.exists(p): csv.writer(open(p, 'w'), lineterminator='\n').writerow(HEAD)
        done[k] = {int(r['item']) for r in csv.DictReader(open(p)) if r['verdict'] == V}
    z = json.load(open(CO+'/roots_840.json'))['sat']; todo = [('r', r) for r in z if r['config'] not in done['roots']]
    if todo:
        os.chdir(TH); sys.path.insert(0, TH); import shard, local
        e, cells, _, prior, live, _, _, _ = shard.setup('imp_23_32', 23, 32, '-'); assert e == 76 and json.load(open(CO+'/roots_840.json'))['key'][1] == prior
        G.update(local=local, cell=cells[0], live={k: live({(0, r['config']) for r in z[:k]})[0] for k in {r['after'] for r in z}})
    sys.path.insert(0, os.path.dirname(CO)); import henc; G['henc'] = henc
    seen = {}
    for f in 'ab':
        for r in csv.reader(open(CO+'/runs119_%s.csv' % f)): assert r[7] == V; seen.setdefault((r[2], r[3]), {})[f] = (r[4], r[5], int(r[6]), float(r[8]))
    once = [(int(r['index']), r['types'], list(seen[r['pdist'], r['types']].values())[0]) for r in csv.DictReader(open(CO+'/list119.csv')) if len(seen[r['pdist'], r['types']]) == 1]
    print('roots to do', len(todo), 'cubes run once', len(once), flush=True)
    J = sorted(todo, key=lambda a: -a[1]['seconds']) + [('c', x) for x in sorted(once, key=lambda x: x[2][3]) if x[0] not in done['cubes']]
    with Pool(NJ) as P:
        for k, r in P.imap_unordered(job, J):
            with open('%s/%s.csv' % (HERE, k), 'a') as f: csv.writer(f, lineterminator='\n').writerow(r)
            if not (r[2] and r[3] and r[4] == V): print('DIFFERENT', k, r, flush=True)
    print('finished', flush=True)


if __name__ == '__main__': main()
