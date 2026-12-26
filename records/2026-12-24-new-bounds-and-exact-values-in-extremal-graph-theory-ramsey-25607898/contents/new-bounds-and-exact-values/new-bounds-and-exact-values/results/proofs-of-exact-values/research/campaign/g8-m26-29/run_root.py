#!/usr/bin/env python3
"""Refute every case of shapes.py for one job.   run_root.py M N E r2 c2 [--jobs 4] [--first 200] [--timeout 900] [--out DIR]
Each CNF goes to CaDiCaL (--lrat); the proof is streamed through FIFOs, hashed, and checked by cake_lpr.
Phase 1 tries every case for --first seconds.  Phase 2 replaces each case left over by its sub-cases of Lemma 6
(column `counts`; empty = whole case), with --timeout seconds each.  A case is done if it, or all its sub-cases,
are `s VERIFIED UNSAT`.  Only such lines are in cases_M_N_E.csv; failures go to failed_M_N_E.csv.  Restartable.
The job is proved only if the last line printed says "ALL VERIFIED"."""
import argparse
import csv
import hashlib
import os
import subprocess
import sys
import tempfile
import threading
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from encode_root import build, fix_first_leaf, show, split_rows, write  # noqa: E402
from shapes import cases                    # noqa: E402

BIN = os.path.join(HERE, '../../f42-work/bin')
OK = 's VERIFIED UNSAT'
DIG = "0123456789abcdefghijklmnopqrstuvwxyz"


def name(c):
    return show(c[0]), ''.join(DIG[k] for k in c[1]) or '-'


def run(arg):
    job, c, counts, timeout, tmp = arg
    base = os.path.join(tmp, 'w%d' % os.getpid())
    cnf, f1, f2 = base + '.cnf', base + '.p1', base + '.p2'
    enc, x = build(*job, *c)
    if counts:
        fix_first_leaf(enc, x, *c, counts)
    write(job[0], job[1], enc, cnf)
    csha = hashlib.sha256(open(cnf, 'rb').read()).hexdigest()
    for f in (f1, f2):
        if os.path.exists(f):
            os.remove(f)
        os.mkfifo(f)
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=1800', '--CML_STACK_SIZE=300', cnf, f2],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    t0 = time.time()
    so = subprocess.Popen([BIN + '/cadical', '-q', '--unsat', '-t', str(timeout), '--lrat', '--binary=false', cnf, f1],
                          stdout=subprocess.DEVNULL)
    h, nb, err = hashlib.sha256(), 0, ''
    try:
        with open(f1, 'rb') as a, open(f2, 'wb') as b:
            while True:
                x = a.read(1 << 20)
                if not x:
                    break
                h.update(x)
                nb += len(x)
                b.write(x)
    except BrokenPipeError:
        err = ' checker stopped reading'
        so.kill()
    rc = so.wait()
    sec = time.time() - t0
    out = ck.communicate()[0].strip().splitlines()
    good = rc == 20 and ck.returncode == 0 and out == [OK] and not err
    verdict = OK if good else 'NOT CERTIFIED solver_rc=%d checker_rc=%s%s' % (rc, ck.returncode, err)
    return list(name(c)) + ['.'.join(map(str, counts)), csha, h.hexdigest(), nb, verdict, '%.1f' % sec]


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    for x in ('M', 'N', 'E', 'r2', 'c2'):
        ap.add_argument(x, type=int)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--first', type=int, default=200)
    ap.add_argument('--timeout', type=int, default=900)
    ap.add_argument('--out', default=HERE, help='folder of the ledger')
    a = ap.parse_args()
    job = (a.M, a.N, a.E, a.r2, a.c2)
    path = os.path.join(a.out, 'cases_%d_%d_%d.csv' % job[:3])
    HEAD = 'shape,sizes,counts,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n'
    for p in (path, path.replace('cases_', 'failed_')):
        if not os.path.exists(p):
            open(p, 'w').write(HEAD)
    done = {(r['shape'], r['sizes'], r['counts']) for r in csv.DictReader(open(path)) if r['verdict'] == OK}
    L, t0 = cases(*job), time.time()

    def subs(c):
        return split_rows(a.N, a.r2, a.c2, *c)

    def finished(c):
        return name(c) + ('',) in done or all(name(c) + ('.'.join(map(str, t)),) in done for t in subs(c))

    def phase(pool, tmp, todo, timeout):
        for r in pool.imap_unordered(run, [(job, c, t, timeout, tmp) for c, t in todo]):
            good = r[6] == OK
            with open(path if good else path.replace('cases_', 'failed_'), 'a') as f:
                csv.writer(f, lineterminator='\n').writerow(r)
            if good:
                done.add(tuple(r[:3]))

    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, Pool(a.jobs) as pool:
        phase(pool, tmp, [(c, ()) for c in L if not finished(c)], a.first)
        todo = [(c, t) for c in L if not finished(c) for t in subs(c)
                if name(c) + ('.'.join(map(str, t)),) not in done]
        print(job, 'sub-cases to run:', len(todo), flush=True)
        phase(pool, tmp, todo, a.timeout)
    bad = [name(c) for c in L if not finished(c)]
    print('%s: %d cases, %d not certified, %.0f s wall: %s' % (job, len(L), len(bad), time.time() - t0,
          'ALL VERIFIED' if L and not bad else bad), flush=True)
