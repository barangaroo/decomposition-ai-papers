"""Search for a small hypothesis set, dropping whole blocks first.  Each attempt: the bounds that enter the CNFs must keep their value, then referee_check.py must pass on a folder with the
reduced assumes file.  The result still has to be confirmed with G8BOUNDS=... audit.py.   Usage: minimize_fast.py m n e OUT.csv jobs seconds [a,b a,b ...]
The optional cells are tried first: all together, then one by one."""
import csv, os, subprocess, sys, tempfile
import bounds
m, n, e, out, J, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5], float(sys.argv[6]); H = bounds.HERE; t = '%d_%d_%d' % (m, n, e)
def closure(core):
    U = {}
    for s in range(1, m + n + 1):
        for a in range(0, s // 2 + 1):
            b = s - a
            if a == 0: U[a, b] = 0; continue
            if a <= 2: U[a, b] = b if a == 1 else b + 1; continue
            U[a, b] = min(bounds.step(U[a, b - 1] if b > a else U[b - 1, a], b), bounds.step(U[a - 1, b], a), core.get((a, b), 10**9))
    return U
K = [(1, 1), (1, 2), (1, 3), (2, 1), (3, 1), (2, 2)]; key = lambda U: [U[min(m - a, n - b), max(m - a, n - b)] for a, b in K]
full = bounds.core(m, n); ref = key(closure(full)); d = tempfile.mkdtemp(dir=os.environ['SCR'])
for f in os.listdir(H):
    if t in f or f.endswith('.py'): os.symlink(os.path.join(H, f), os.path.join(d, f))
def ok(c):
    if key(closure(c)) != ref: return False
    p = '%s/assumes_%d_%d.csv' % (d, m, n)
    if os.path.lexists(p): os.remove(p)
    open(p, 'w').write('m,n,ex_at_most\n' + ''.join('%d,%d,%d\n' % (a, b, v) for (a, b), v in sorted(c.items())))
    try: return 'REFEREE PASS' in subprocess.run([sys.executable, H + '/referee_check.py', str(m), str(n), str(e), '--dir', d, '--jobs', J], capture_output=True, text=True, timeout=T).stdout
    except subprocess.TimeoutExpired: return False
cur = dict(full); first = [tuple(map(int, x.split(','))) for x in sys.argv[7:]]
for blk in ([first] if len(first) > 1 else []) + [[x] for x in first]:
    c = {k: v for k, v in cur.items() if k not in blk}
    if len(c) < len(cur): g = ok(c); print('priority', blk, 'dropped' if g else 'NEEDED (or check timed out)', flush=True); cur = c if g else cur
size = max(1, len(cur) // 2)
while True:
    ks = sorted(cur); i = 0
    while i < len(ks):
        blk = ks[i:i + size]; c = {k: v for k, v in cur.items() if k not in blk}
        if ok(c): cur = c; print('dropped', len(blk), 'left', len(cur), flush=True)
        i += size
    if size == 1: break
    size = max(1, size // 2)
open(out, 'w').write('m,n,ex_at_most\n' + ''.join('%d,%d,%d\n' % (a, b, v) for (a, b), v in sorted(cur.items()))); print('RESULT', cur)
