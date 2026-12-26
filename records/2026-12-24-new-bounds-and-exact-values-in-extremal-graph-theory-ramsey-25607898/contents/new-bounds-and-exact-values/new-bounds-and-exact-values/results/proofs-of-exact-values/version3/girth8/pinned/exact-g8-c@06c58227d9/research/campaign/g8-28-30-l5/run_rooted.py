#!/usr/bin/env python3
"""Refute every (degree pair, root type) of one cell with CaDiCaL LRAT proofs checked by cake_lpr.
Usage: run_rooted.py m n e [--jobs 4] [--timeout 120] [--lines i,j,..]
Reads pairs_m_n_e.txt (output of filter_pairs.py).  Root: a row of the largest degree, unless ROOT below says otherwise.
Appends to rooted_m_n_e.csv; verified jobs are skipped on restart."""
import argparse, ast, csv, hashlib, os, subprocess, sys, tempfile, time
from multiprocessing import Pool
import bounds
from rooted import types, build
HERE = bounds.HERE; BIN = HERE + '/../../f42-work/bin'
ROOT = {}      # (m,n,line) -> ('row'|'col', degree)
ex = lambda d: [k for k in sorted(d) for _ in range(d[k])]
fmt = lambda ty: ' '.join('%d:%s' % (k, '.'.join(map(str, t))) for k, t in ty)

def pairs(m, n, e):
    out = []
    for l in open('%s/pairs_%d_%d_%d.txt' % (HERE, m, n, e)):
        a, b = l.split('|'); out.append((ex(ast.literal_eval(a.strip())), ex(ast.literal_eval(b[:b.index('}') + 1].strip()))))
    return out

def jobs(m, n, e, line, R, C):
    side, D = ROOT.get((m, n, line), ('row', max(R))); req = bounds.table(m, n, e)
    if side == 'col': R, C = C, R; req = [list(x) for x in zip(*req)]
    return [(line, side, D, R, C, ty, req) for ty in types(R, C, D, len(R), len(C), req)]

def dimacs(nv, cl): return 'p cnf %d %d\n' % (nv, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)

def run(a):
    (line, side, D, R, C, ty, req), tmp, timeout, opt = a
    txt = dimacs(*build(R, C, D, ty, req, cyc='c' in opt, blk='b' in opt)); base = os.path.join(tmp, '%d_%s' % (line, hashlib.md5(fmt(ty).encode()).hexdigest()[:12]))
    cnf, f1, f2 = base + '.cnf', base + '.p1', base + '.p2'; open(cnf, 'w').write(txt); csha = hashlib.sha256(txt.encode()).hexdigest()
    for f in (f1, f2): os.mkfifo(f)
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=' + os.environ.get('CAKEHEAP', '1500'), '--CML_STACK_SIZE=300', cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    t0 = time.time(); so = subprocess.Popen([BIN + '/cadical', '-q', '-t', str(timeout), '--lrat', '--binary=false', cnf, f1], stdout=subprocess.DEVNULL)
    h = hashlib.sha256(); nb = 0; err = ''
    with open(f1, 'rb') as x:
        try:
            with open(f2, 'wb') as y:
                while True:
                    d = x.read(1 << 20)
                    if not d: break
                    h.update(d); nb += len(d); y.write(d)
        except BrokenPipeError: err = ' pipe'; so.kill()
    rc = so.wait(); sec = time.time() - t0; o = ck.communicate()[0].strip().splitlines(); v = o[-1] if o else ''
    ok = rc == 20 and ck.returncode == 0 and v == 's VERIFIED UNSAT' and not err
    for f in (cnf, f1, f2): os.remove(f)
    return [line, side, D, fmt(ty), csha, h.hexdigest() if ok else '', nb if ok else '', v if ok else 'NOT CERTIFIED rc=%d%s' % (rc, err), '%.1f' % sec, opt]

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); [ap.add_argument(x, type=int) for x in ('m', 'n', 'e')]
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=int, default=120); ap.add_argument('--lines')
    a = ap.parse_args(); path = '%s/rooted_%d_%d_%d.csv' % (HERE, a.m, a.n, a.e); done = set()
    if os.path.exists(path): done = {(int(r['pair']), r['type']) for r in csv.DictReader(open(path)) if r['verdict'] == 's VERIFIED UNSAT'}
    else: open(path, 'w').write('pair,side,D,type,cnf_sha,proof_sha,proof_bytes,verdict,seconds,opt\n')
    sel = set(map(int, a.lines.split(','))) if a.lines else None
    J = [j for i, (R, C) in enumerate(pairs(a.m, a.n, a.e)) if sel is None or i in sel for j in jobs(a.m, a.n, a.e, i, R, C)]
    T = [j for j in J if (j[0], fmt(j[5])) not in done]; print(len(J), 'jobs,', len(T), 'to do', flush=True); bad = 0
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, Pool(a.jobs) as p:
        for r in p.imap_unordered(run, [(j, tmp, a.timeout, '') for j in T]):
            csv.writer(open(path, 'a'), lineterminator='\n').writerow(r)
            if r[7] != 's VERIFIED UNSAT': bad += 1; print('BAD', r[0], r[3], r[7], flush=True)
    print('finished, not certified:', bad)
