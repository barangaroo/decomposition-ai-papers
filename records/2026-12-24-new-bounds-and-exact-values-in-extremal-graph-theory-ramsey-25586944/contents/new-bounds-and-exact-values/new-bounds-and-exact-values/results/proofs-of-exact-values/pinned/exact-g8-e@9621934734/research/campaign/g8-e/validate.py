#!/usr/bin/env python3
"""Encoder tests.  (1) brute-force ex(m,n) with no SAT and no symmetry breaking (own code, m<=6) ;
(2) S_m(L,W) with the full pivot cover must be SAT at e=ex and UNSAT at ex+1 in EVERY option set ;
(3) every model is decoded to a bipartite graph whose girth and edge count are checked by BFS."""
import itertools, subprocess, sys, os, tempfile
import run_cert as R
H = R.H; CAD = R.BIN + '/cadical'
def girth_ok(m, lines):
    n = len(lines); adj = {('r', i): set() for i in range(m)}
    for j, l in enumerate(lines):
        adj[('c', j)] = {('r', i) for i in l}
        for i in l: adj[('r', i)].add(('c', j))
    for s in adj:
        d = {s: 0}; par = {s: None}; q = [s]
        for u in q:
            for v in adj[u]:
                if v == par[u]: continue
                if v in d:
                    if d[u] + d[v] + 1 < 8: return False
                else: d[v] = d[u] + 1; par[v] = u; q.append(v)
    return True
def brute(m, n):
    """max edges, columns chosen as subsets in non-increasing size order; plain backtracking."""
    subs = sorted((s for k in range(m, 0, -1) for s in itertools.combinations(range(m), k)), key=lambda s: -len(s))
    best = 0
    def rec(i, cols, e):
        nonlocal best
        best = max(best, e)
        if len(cols) == n: return
        for t in range(i, len(subs)):
            if e + len(subs[t]) * (n - len(cols)) <= best: break
            if girth_ok(m, cols + [subs[t]]): rec(t, cols + [subs[t]], e + len(subs[t]))
    rec(0, [], 0); return best
def solve(m, L, W, D, ps, extra):
    f = tempfile.mktemp('.cnf'); subprocess.run([sys.executable, H + '/encode_pts.py', *map(str, (m, L, W, D)), ps, f] + extra, check=True)
    r = subprocess.run([CAD, '-q', f], capture_output=True, text=True); os.remove(f)
    if r.returncode == 20: return False
    val = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l[1:].split()}
    P = {}; k = 0
    for i, j in itertools.combinations(range(m), 2): k += 1; P[i, j] = P[j, i] = k in val
    lines = {tuple(sorted([i, j] + [c for c in range(m) if c not in (i, j) and P[i, c] and P[j, c]])) for i, j in itertools.combinations(range(m), 2) if P[i, j]}
    assert len(lines) >= L and sum(len(l) - 2 for l in lines) >= W and girth_ok(m, sorted(lines)), 'BAD MODEL'
    return True
def cover_sat(m, L, W, extra): return any([solve(m, L, W, D, '-'.join(map(str, p)), extra) for D, p in R.cover(m, L, W, [])])
if __name__ == '__main__':
    ok = True
    for m, n in [(4, 4), (4, 5), (5, 5), (5, 6), (6, 6), (5, 7), (6, 7)]:
        ex = brute(m, n)
        for name, extra in [('plain', []), ('gamma', ['--gamma']), ('nosb', ['--nosb'])]:
            if ex < 2 * n: 
                r = 'skip(ex<2n)'
            else:
                a, b = cover_sat(m, n, ex - 2 * n, extra), cover_sat(m, n, ex + 1 - 2 * n, extra)
                r = 'OK' if a and not b else 'BAD'; ok &= r == 'OK'
            print(m, n, 'ex(brute)=', ex, name, r, flush=True)
    # known values from certified ledgers / Afzaly-McKay graphs (SAT side checked by BFS)
    for m, n, ex in [(7, 10, 20), (9, 9, 22), (10, 7, 20), (10, 10, 25)]:
        a, b = cover_sat(m, n, ex - 2 * n, ['--gamma']), cover_sat(m, n, ex + 1 - 2 * n, ['--gamma'])
        r = 'OK' if a and not b else 'BAD'; ok &= r == 'OK'; print(m, n, ex, 'cover', r, flush=True)
    print('ALL OK' if ok else 'FAILED')
