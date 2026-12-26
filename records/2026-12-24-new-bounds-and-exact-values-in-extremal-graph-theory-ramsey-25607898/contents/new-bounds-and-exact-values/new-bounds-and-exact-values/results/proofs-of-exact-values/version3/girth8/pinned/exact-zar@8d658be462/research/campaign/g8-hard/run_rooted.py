#!/usr/bin/env python3
"""Refute every (degree pair, root type) of one cell with CaDiCaL LRAT proofs checked by cake_lpr.
Usage: run_rooted.py m n e [--jobs 4] [--timeout 120] [--lines i,j,..]
Reads pairs_m_n_e.txt (output of filter_pairs.py).  Root: a row of the largest degree, unless ROOT below says otherwise.
Appends to rooted_m_n_e.csv; verified jobs are skipped on restart."""
import argparse, ast, csv, json, hashlib, os, subprocess, sys, tempfile, time
from multiprocessing import Pool
import bounds, caps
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

def MNE(side, R, C): return (len(R), len(C), sum(R)) if side == 'row' else (len(C), len(R), sum(R))

def dimacs(nv, cl): return 'p cnf %d %d\n' % (nv, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)

def prove(txt, base, timeout):
    """(cnf_sha, proof_sha, proof_bytes, verdict, seconds); verdict is 's VERIFIED UNSAT' only if cake_lpr accepted CaDiCaL's LRAT proof"""
    cnf, f1, f2 = base + '.cnf', base + '.p1', base + '.p2'; open(cnf, 'w').write(txt); csha = hashlib.sha256(txt.encode()).hexdigest()
    for f in (f1, f2): os.mkfifo(f)
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=' + os.environ.get('CAKE_HEAP', '1500'), '--CML_STACK_SIZE=300', cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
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
    return csha, h.hexdigest() if ok else '', nb if ok else '', v if ok else 'NOT CERTIFIED rc=%d%s%s' % (rc, err, ' checker: ' + v.replace(',', ';')[:80] if v or err else ''), '%.1f' % sec

def run(a):
    (line, side, D, R, C, ty, req), tmp, timeout, opt = a
    cp = (); extra = None
    if 'r' in opt:       # caps for this root, using the ledger rows present now
        mne = MNE(side, R, C); R0, C0 = (R, C) if side == 'row' else (C, R); led = '%s/ad_%d_%d_%d.csv' % ((HERE,) + mne)
        rows = list(csv.DictReader(open(led))); root = (int(side == 'col'), D, fmt(ty))
        dead = [(int(x['side'] == 'col'), int(x['D']), x['type']) for x in rows if int(x['pair']) == line and x['verdict'] == 's VERIFIED UNSAT']
        z = caps.compute_rooted(R0, C0, *mne, root, dead)
        if z is None: return [line, side, D, fmt(ty), '', '', '', 'LP EXCLUDES TYPE', '0', opt]
        lst = caps.pack(*z); need = caps.check(R0, C0, *mne, lst, root, dead); assert need is not None
        extra = dict(pair=line, side=side, D=D, type=fmt(ty), upto=len(rows), needs=[[('row', 'col')[s], g, t] for s, g, t in need], caps=lst); cp = caps.oriented([(q[0], q[1], tuple(q[2]), q[3]) for q in lst], side)
    elif 'k' in opt: cp = caps.oriented(caps.load(*MNE(side, R, C))[line], side)
    txt = dimacs(*build(R, C, D, ty, req, cyc='c' in opt, blk='b' in opt, caps=cp)); base = os.path.join(tmp, '%d_%s' % (line, hashlib.md5(fmt(ty).encode()).hexdigest()[:12]))
    csha, psha, nb, v, sec = prove(txt, base, timeout); ok = v == 's VERIFIED UNSAT'
    if ok and extra:
        extra['cnf_sha'] = csha
        import fcntl
        with open('%s/rcaps_%d_%d_%d.jsonl' % ((HERE,) + MNE(side, R, C)), 'a') as g: fcntl.flock(g, fcntl.LOCK_EX); g.write(json.dumps(extra, separators=(',', ':')) + '\n')
    return [line, side, D, fmt(ty), csha, psha, nb, v, sec, opt]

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
