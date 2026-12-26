"""Search for a small hypothesis set with which audit.py still passes.  Usage: minimize.py m n e START.csv PROVED.csv OUT.csv jobs
Hypotheses not in PROVED.csv are tried for removal first, large cells first, in blocks that are halved when a block cannot go.  Every accepted
step is a full audit.py run (pair list, certificates and CNF hashes with only those bounds), so the result is a valid input list; it need not be the smallest."""
import csv, os, signal, subprocess, sys, time
H = os.path.dirname(os.path.abspath(__file__)); m, n, e, a, pr, o, j = sys.argv[1:8]
S = [tuple(int(r[k]) for k in ('m', 'n', 'ex_at_most')) for r in csv.DictReader(open(a))]
PR = {}
for r in csv.DictReader(open(pr)): k = int(r['m']), int(r['n']); PR[k] = min(PR.get(k, 10**9), int(r['ex']))
proved = lambda x: PR.get(x[:2], 10**9) <= x[2]
def ok(X):
    p = o + '.tmp'; open(p, 'w').write('m,n,ex_at_most\n' + ''.join('%d,%d,%d\n' % x for x in X))
    pr_ = subprocess.Popen([sys.executable, H + '/audit.py', m, n, e, j], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                           env=dict(os.environ, G8BOUNDS=p), start_new_session=True)
    try: return 'AUDIT PASS' in pr_.communicate(timeout=LIMIT)[0]
    except subprocess.TimeoutExpired: os.killpg(pr_.pid, signal.SIGKILL); pr_.wait(); return False     # too many pairs: treated as "needed"
LIMIT = 3600; t0 = time.time()
assert ok(S), 'audit fails with the full list'
LIMIT = 5 + 2 * (time.time() - t0)
def drop(block):
    global S
    if not block: return
    T = [x for x in S if x not in block]
    if ok(T): S = T
    elif len(block) > 1: h = len(block) // 2; drop(block[:h]); drop(block[h:])
for group in ([x for x in S if not proved(x)], [x for x in S if proved(x)]): drop(sorted(group, key=lambda x: -x[0] - x[1]))
for x in list(S): drop([x])
open(o, 'w').write('m,n,ex_at_most\n' + ''.join('%d,%d,%d\n' % x for x in sorted(S))); os.remove(o + '.tmp')
print(m, n, e, 'minimal', len(S), 'inputs; not proved yet:', [x for x in S if not proved(x)], 'proved:', [x for x in S if proved(x)], flush=True)
