#!/usr/bin/env python3
"""Greedy small input set for coverage.py.  Usage: ZAR=.. minimize_cov.py m n e START.csv OUT.csv   (columns m,n,ex or ex_at_most)"""
import csv, os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); m, n, e, a, o = sys.argv[1:]
sys.path.insert(0, os.environ['ZAR']); os.environ['G8BOUNDS'] = a; import bounds
S = [(str(x), str(y), str(v)) for (x, y), v in sorted(bounds.core(int(m), int(n)).items(), key=lambda t: (sum(t[0]), t[0]))]
def ok(X):
    p = o + '.tmp'; open(p, 'w').write('m,n,ex_at_most\n' + ''.join(','.join(x) + '\n' for x in X))
    try: return subprocess.run([sys.executable, H + '/coverage.py', m, n, e], capture_output=True, env=dict(os.environ, G8BOUNDS=p, NOTABLE='1'), timeout=int(os.environ.get('LIM', 25))).returncode == 0
    except subprocess.TimeoutExpired: return False      # weak bounds make the pair list explode; keeping the inputs is always safe
assert ok(S)
k = max(1, len(S) // 2)          # drop blocks first, then single inputs
while k:
    i = 0
    while i < len(S):
        T = S[:i] + S[i + k:]
        if ok(T): S = T
        else: i += k
    k //= 2
open(o, 'w').write('m,n,ex_at_most\n' + ''.join(','.join(x) + '\n' for x in S)); os.remove(o + '.tmp'); assert subprocess.run([sys.executable, H + '/coverage.py', m, n, e], env=dict(os.environ, G8BOUNDS=o)).returncode == 0; print('minimal', S)
