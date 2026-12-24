"""Greedy search for a small hypothesis set with which audit.py still passes (certificates and CNF hashes).  Usage: minimize.py m n e START.csv OUT.csv jobs [seconds per attempt]"""
import csv, os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); m, n, e, a, o, j = sys.argv[1:7]; LIMIT = float(sys.argv[7]) if len(sys.argv) > 7 else 600
S = [(r['m'], r['n'], r['ex_at_most']) for r in csv.DictReader(open(a))]
def ok(X):
    p = o + '.tmp'; open(p, 'w').write('m,n,ex_at_most\n' + ''.join(','.join(x) + '\n' for x in X))
    try: return 'AUDIT PASS' in subprocess.run([sys.executable, H + '/audit.py', m, n, e, j], capture_output=True, text=True, env=dict(os.environ, G8BOUNDS=p), timeout=LIMIT).stdout
    except subprocess.TimeoutExpired: return False      # counts as 'cannot drop' (the pair list can explode with weak bounds)
assert ok(S)
for x in list(S):
    T = [y for y in S if y != x]
    if ok(T): S = T; print('dropped', x, len(S), flush=True)
open(o, 'w').write('m,n,ex_at_most\n' + ''.join(','.join(x) + '\n' for x in S)); os.remove(o + '.tmp'); print('minimal', S)
