#!/usr/bin/env python3
"""Empty the class of degree-3 or degree-4 rows of the pair, type by type.  State: split_log.jsonl (order of kills), split_leaves.csv (one row per refuted vector).
Usage: run_split.py [--jobs 4] [--limits 8,60,600]"""
import argparse, csv, hashlib, json, os, subprocess, time
from multiprocessing import Pool
from splitlp import *
import enc_full
HERE = os.path.dirname(os.path.abspath(__file__)); BIN = HERE + '/../../f42-work/bin/'; TMP = os.environ.get('SCR', '/tmp/scr28') + '/'
LOG, LEAF = HERE + '/live/split_log.jsonl', HERE + '/live/split_leaves.csv'     # working copies, not tracked; snapshots of both are committed one level up
vs = lambda v, f: '/'.join('.'.join('%d%d' % x for x in p) for p in v) + ';%d' % f


def solve(a):
    i, v, f, mode, lim, zero, after = a; b = TMP + 'sp%d' % os.getpid(); t0 = time.time(); txt = enc_full.text(V[i][2], v, f, mode, zero); open(b + '.cnf', 'w').write(txt)
    rc = subprocess.run([BIN + 'cadical', '-q', '--unsat', '-t', str(lim), '--lrat', '--binary=false', b + '.cnf', b + '.lrat'], stdout=subprocess.DEVNULL).returncode; ok = 'RC%d' % rc; ps = ''; pb = 0
    if rc == 20:
        c = subprocess.run([BIN + 'cake_lpr', '--CML_HEAP_SIZE=2500', '--CML_STACK_SIZE=300', b + '.cnf', b + '.lrat'], capture_output=True, text=True)
        ok = 's VERIFIED UNSAT' if c.returncode == 0 and c.stdout.strip().splitlines()[-1:] == ['s VERIFIED UNSAT'] else 'CHECKFAIL'
        H = hashlib.sha256()
        with open(b + '.lrat', 'rb') as x:
            for d in iter(lambda: x.read(1 << 20), b''): H.update(d); pb += len(d)
        ps = H.hexdigest()
    for e in ('.cnf', '.lrat'):
        if os.path.exists(b + e): os.remove(b + e)
    return a, [NAME[i], vs(v, f), mode, hashlib.sha256(txt.encode()).hexdigest(), ps, pb, ok, '%.1f' % (time.time() - t0), after if mode == 'l' else '']


def vec(a): i, z = a; return i, vectors(V[i][2], z)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--limits', default='8,60,600'); a = ap.parse_args(); LIM = list(map(int, a.limits.split(',')))
    log = lambda **k: open(LOG, 'a').write(json.dumps(k) + '\n')
    if not os.path.exists(LEAF): open(LEAF, 'w').write('type,vector,mode,cnf_sha,proof_sha,proof_bytes,verdict,seconds,after\n')
    zero = set()
    if not os.path.exists(LOG):
        for r in csv.DictReader(open(HERE + '/ad_28_30_101.csv')):
            if int(r['pair']) == LINE and r['verdict'] == 's VERIFIED UNSAT': n = '%s %s %s' % (r['side'], r['D'], r['type']); log(ad=n)
    for l in open(LOG): zero.add(BYNAME[list(json.loads(l).values())[0]])
    done = {(r['type'], r['vector']) for r in csv.DictReader(open(LEAF)) if r['verdict'] == 's VERIFIED UNSAT'}; hard = {}; t0 = time.time()
    with Pool(a.jobs) as p:
        cache = {}
        while True:
            new = []; close(zero, new); [log(lp=n) for n in new]
            if certificate(zero, [0] * NV, {}) is not None: print('PAIR CLOSED', round(time.time() - t0), flush=True); break
            todo = [i for i in NAME if V[i][0] == 0 and i not in zero]; cache = dict(p.imap_unordered(vec, [(i, zero) for i in todo], chunksize=1))
            free = [i for i in todo if all((NAME[i], vs(*x)) in done for x in cache[i])]
            if free: [(zero.add(i), log(split=NAME[i]), print('KILLED', NAME[i], 'vectors', len(cache[i]), round(time.time() - t0), flush=True)) for i in free]; continue
            cost = {i: sum(20 * 8 ** hard.get((i, x), 0) for x in cache[i] if (NAME[i], vs(*x)) not in done) for i in todo}
            i = min(cost, key=cost.get); left = [x for x in cache[i] if (NAME[i], vs(*x)) not in done]; lv = min(hard.get((i, x), 0) for x in left)
            if lv >= len(LIM): print('STUCK', NAME[i], len(left), flush=True); break
            J = [x for x in left if hard.get((i, x), 0) == lv]
            print('live', {D: (sum(V[j][1] == D for j in todo), sum(len(cache[j]) for j in todo if V[j][1] == D)) for D in (3, 4)}, '| try', NAME[i], 'level', lv, 'cubes', len(J), 'of', len(cache[i]), round(time.time() - t0), flush=True)
            after = sum(1 for _ in open(LOG))      # mode 'l' uses the types killed by the first `after` lines of the log
            for mode in 'lpr':
                rest = []
                for q, row in p.imap_unordered(solve, [(i,) + x + (mode, LIM[lv], zero, after) for x in J], chunksize=1):
                    if row[6] == 's VERIFIED UNSAT': done.add((row[0], row[1])); csv.writer(open(LEAF, 'a'), lineterminator='\n').writerow(row)
                    else:
                        rest.append((q[1], q[2]))
                        if row[6] not in ('RC0',): print('ATTENTION', row, flush=True)
                J = rest
            for x in J: hard[i, x] = lv + 1
