#!/usr/bin/env python3
"""Run the cases of the plan for a cell: every (profile, w0, t0, thru) of encode_multi.cases for the profiles
that plan.surviving leaves, each streamed CaDiCaL (LRAT) -> sha256 -> cake_lpr.  Results: cases.jsonl.
The encoder is enc10.py.
Usage: run.py WORK JOBS TIMEOUT m,n [m,n ...]   (finished cases are skipped)"""
import hashlib, json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import plan as PL
from encode_multi import cases
BIN = os.path.join(HERE, '../../f42-work/bin/')
OUT = os.path.join(HERE, 'cases.jsonl'); lock = threading.Lock()


def todo(m, n):
    p = min(PL.plan(m, n), key=PL.cost); r = []
    assert p['colmin'] >= 2, 'encode_multi needs all columns of size >= 2'
    for a, q, sl in p['profiles']:
        bigs = tuple(sorted((x for x in a if x > 3), reverse=True))
        for w0, t0, thru in cases(p['rows'], p['cols'], p['E'], bigs):
            r.append((sl, '%d %d %d %s --w0=%d --t0=%d%s' % (p['rows'], p['cols'], p['E'], ','.join(map(str, bigs)) or '0', w0, t0,
                                                             (' --thru=' + ','.join(map(str, thru)) if thru else '') + ' --rowmin=%d' % p['rowmin'])))
    return sorted(r)


def run(work, args, timeout):
    cnf = os.path.join(work, hashlib.md5(args.encode()).hexdigest() + '.cnf'); f1, f2 = cnf + '.p1', cnf + '.p2'
    a = args.split()
    subprocess.run([sys.executable, os.path.join(HERE, 'enc10.py')] + a[:4] + [cnf] + a[4:], check=True, stdout=subprocess.DEVNULL)
    h = hashlib.sha256(); csha = hashlib.sha256(open(cnf, 'rb').read()).hexdigest()
    for f in (f1, f2): os.mkfifo(f)
    t0 = time.time()
    ck = subprocess.Popen([BIN + 'cake_lpr', '--CML_HEAP_SIZE=1200', '--CML_STACK_SIZE=300', cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    so = open(cnf + '.out', 'w')
    sv = subprocess.Popen(['timeout', str(timeout), BIN + 'cadical', '-q', '--lrat', '--binary=false', cnf, f1], stdout=so)
    nb = 0
    try:
        with open(f1, 'rb') as x, open(f2, 'wb') as y:
            while True:
                b = x.read(1 << 20)
                if not b: break
                h.update(b); nb += len(b); y.write(b)
    except BrokenPipeError: sv.kill()
    rc = sv.wait(); so.close(); o = ck.communicate()[0].decode().strip().splitlines()
    r = dict(args=args, cnf_sha=csha, proof_sha=h.hexdigest(), proof_bytes=nb, seconds=round(time.time() - t0, 1),
             solver={10: 'SAT', 20: 'UNSAT', 124: 'TIMEOUT'}.get(rc, 'RC%d' % rc),
             verdict=o[-1] if o and rc == 20 and ck.returncode == 0 else 'NONE')
    if rc == 10: r['model'] = [int(t) for l in open(cnf + '.out') if l[0] == 'v' for t in l.split()[1:] if int(t) > 0]
    for f in (cnf, f1, f2, cnf + '.out'): os.remove(f)
    with lock, open(OUT, 'a') as f: f.write(json.dumps(r) + '\n')
    return r


if __name__ == '__main__':
    work, jobs, timeout = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); os.makedirs(work, exist_ok=True)
    done = {}
    if os.path.exists(OUT):
        for l in open(OUT):
            r = json.loads(l)
            if r['verdict'] == 's VERIFIED UNSAT': done[r['args']] = r
    with ThreadPoolExecutor(jobs) as ex:
        js = [(c, [(a, ex.submit(run, work, a, timeout)) for _, a in todo(*map(int, c.split(','))) if a not in done]) for c in sys.argv[4:]]
        for c, fs in js:
            rs = [f.result() for _, f in fs]; bad = [(r['args'], r['solver']) for r in rs if r['verdict'] != 's VERIFIED UNSAT']
            print(c, 'cases', len(todo(*map(int, c.split(',')))), 'run', len(rs), 'bad', bad, 'cpu %.0f' % sum(r['seconds'] for r in rs), flush=True)
