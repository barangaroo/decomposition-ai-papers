#!/usr/bin/env python3
"""Refute degree pairs: alternate certified SAT refutations of single root types with the neighbourhood LP.
Usage: adaptive.py m n e [--jobs 4] [--budgets 15,60,300,1500] [--lines ..]
Per pair: choose the LP solution that uses untried types least; if it uses one, run that type (cadical --lrat | cake_lpr) with the current time
limit; if verified UNSAT, its count is fixed to 0.  Before that, types are fixed to 0 by exact 'LP steps' (see lpkill).  When the LP is infeasible the pair is done and an integer Farkas vector is saved.
Ledger ad_m_n_e.csv (one row per verified type), certificates in farkas_m_n_e.jsonl, log on stdout."""
import argparse, csv, json, os, tempfile, fcntl
from multiprocessing import Pool
import bounds, nbhd_lp as L
from run_rooted import pairs, run, fmt
HERE = bounds.HERE
def append(path, line):
    with open(path, 'a') as f: fcntl.flock(f, fcntl.LOCK_EX); f.write(line + '\n')
HARD = {}; OPT = os.environ.get('OPT', 'b')     # encoder options (rooted.build) , recorded in the ledger
def area(v, m, n):
    side, D, ty = v; a, b = (m, n) if side == 0 else (n, m)
    return (a - 1 - sum(k - 1 for k, _ in ty)) * (b - D)
def pair(a):
    m, n, e, line, R, C, budgets, tmp, led, far = a
    V, keys, h, A = L.model(R, C, m, n, e); rq = bounds.table(m, n, e); rt = [list(x) for x in zip(*rq)]
    zero = set(); names = {(('row', 'col')[s], D, fmt(ty)): i for i, v in enumerate(V) if v[0] != 'slack' for s, D, ty in [v]}
    for r in csv.DictReader(open(led)):
        if int(r['pair']) == line and r['verdict'] == 's VERIFIED UNSAT': zero.add(names[r['side'], int(r['D']), r['type']])
    spent = 0; steps = []; last = {}
    def lpkill(i):       # LP plus "one vertex of type i" infeasible  =>  the integer count of type i is 0
        y = L.farkas(V, keys, h - A[:, [i]].toarray().ravel(), A, zero)
        if y is None: return False
        s, D, ty = V[i]; steps.append([('row', 'col')[s], D, fmt(ty), pack(y)]); zero.add(i); return True
    def pack(y): return [[list(k), v] for k, v in zip(keys, y) if v]
    for B in budgets:
        hard = set()
        while True:
            z = L.solve(V, h, A, zero, [0 if i in hard or V[i][0] == 'slack' else 1 for i in range(len(V))])
            if z.status == 2:
                y = L.farkas(V, keys, h, A, zero)
                if y is None: return line, 'LP infeasible but no exact certificate', len(zero), spent
                append(far, json.dumps(dict(pair=line, R=R, C=C, steps=steps, y=pack(y)), separators=(',', ':')))
                return line, 'DONE (%d LP steps)' % len(steps), len(zero), spent
            if z.status != 0: return line, 'LP status %d' % z.status, len(zero), spent
            act = [i for i in range(len(V)) if z.x[i] > 1e-7 and V[i][0] != 'slack']
            if sum([lpkill(i) for i in act if last.get(i) != len(zero) and z.x[i] < 1 - 1e-7]): continue
            for i in act: last[i] = len(zero)
            sup = [i for i in act if i not in hard]
            if not sup:
                live = [i for i in range(len(V)) if V[i][0] != 'slack' and i not in zero and last.get(i) != len(zero)]
                if sum([lpkill(i) for i in live]): continue
                break
            i = min(sup, key=lambda i: area(V[i], m, n)); s, D, ty = V[i]; key = '%d %s %d %s' % (line, 'rc'[s], D, fmt(ty))
            if B == 0 or HARD.get(key, 0) >= B: hard.add(i); continue
            q = (line, 'row', D, R, C, ty, rq) if s == 0 else (line, 'col', D, C, R, ty, rt)
            r = run((q, tmp, B, OPT)); spent += float(r[8])
            if r[7] == 's VERIFIED UNSAT': zero.add(i); append(led, ','.join(map(str, r)))
            else: hard.add(i); append(os.environ['SCR'] + '/../hard_%d_%d_%d.txt' % (m, n, e), json.dumps([key, B])); print('  hard', B, r[:4], r[7], flush=True)
    return line, 'OPEN, hard types %d' % len(hard), len(zero), spent
if __name__ == '__main__':
    ap = argparse.ArgumentParser(); [ap.add_argument(x, type=int) for x in ('m', 'n', 'e')]
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--budgets', default='15,60,300,1500'); ap.add_argument('--lines')
    a = ap.parse_args(); t = '%d_%d_%d' % (a.m, a.n, a.e); led, far = HERE + '/ad_%s.csv' % t, HERE + '/farkas_%s.jsonl' % t
    if not os.path.exists(led): open(led, 'w').write('pair,side,D,type,cnf_sha,proof_sha,proof_bytes,verdict,seconds,opt\n')
    done = {json.loads(l)['pair'] for l in open(far)} if os.path.exists(far) else set(); sel = set(map(int, a.lines.split(','))) if a.lines else None
    hf = os.environ['SCR'] + '/../hard_%s.txt' % t
    if os.path.exists(hf): HARD.update({k: b for k, b in map(json.loads, open(hf))})
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, Pool(a.jobs) as p:
        J = [(a.m, a.n, a.e, i, R, C, list(map(int, a.budgets.split(','))), tmp, led, far) for i, (R, C) in enumerate(pairs(a.m, a.n, a.e)) if i not in done and (sel is None or i in sel)]
        for r in p.imap_unordered(pair, J, chunksize=1): print('PAIR %d: %s; types refuted %d, solver %.0f s' % r, flush=True)
    print('end')
