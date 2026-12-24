#!/usr/bin/env python3
"""Production-size planted systems (m=17,18,19) with the production rule strings, own code. P fixed to a labelling that is
lexicographically maximal under the listed involutions: full CNF must be SAT at the system's (L,W), UNSAT at L+1, W+1, and with
a rule it violates.  usage: planted.py WORKDIR seed reps"""
import itertools, random, subprocess, sys, os
from brute import valid
W0, seed, reps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed)
CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'; tmp = f'{W0}/pl{os.getpid()}.cnf'
def gq():
    pt = list(itertools.combinations(range(6), 2)); ix = {p: i for i, p in enumerate(pt)}
    L = [frozenset(ix[p] for p in t) for t in itertools.combinations(pt, 3) if len(set(sum(t, ()))) == 6]
    return L, [[ix[p] for p in pt if v in p] for v in range(6)]
def gq_plus(m):
    L, ov = gq(); return m, L + [frozenset((15 + k, u)) for k in range(m - 15) for u in ov[k]]
CFG = {}
def cyc(m):
    """triangle-free m_3 configuration with a Z_3 symmetry (every point on three 3-lines), by randomised exact search"""
    if m in CFG: return m, CFG[m]
    g = lambda v: v if v >= m - m % 3 else v - v % 3 + (v + 1) % 3
    orb = {frozenset((t, frozenset(map(g, t)), frozenset(map(g, map(g, t))))) for t in map(frozenset, itertools.combinations(range(m), 3))}
    orb = [list(o) for o in orb if valid(o)]
    def rec(L, C):
        dg = [sum(v in l for l in L) for v in range(m)]
        if min(dg) == 3: return L
        C = [o for o in C if all(dg[v] + sum(v in l for l in o) <= 3 for l in o for v in l) and not any(l in L for l in o) and valid(L + o)]
        v = min((v for v in range(m) if dg[v] < 3), key=lambda v: sum(any(v in l for l in o) for o in C)); K = [o for o in C if any(v in l for l in o)]; rnd.shuffle(K)
        for o in K:
            r = rec(L + o, C)
            if r: return r
    CFG[m] = rec([], orb); print('config', m, bool(CFG[m]), flush=True); return m, CFG[m]
def grid(m, r):
    c = m // r; return m, [frozenset(i * c + j for j in range(c)) for i in range(r)] + [frozenset(i * c + j for i in range(r)) for j in range(c)]
def rand(m):
    L = []
    for k in [5, 4, 4] + [3] * 200 + [2] * 200:
        s = frozenset(rnd.sample(range(m), k))
        if s not in L and all(len(s & l) < 2 for l in L) and valid_add(L, s): L.append(s)
    return m, L
def valid_add(L, s):
    T = [l for l in L if l & s]
    return not any((a & b) and len((a & b) | (a & s) | (b & s)) == 3 for a, b in itertools.combinations(T, 2))
def densify(m, L):
    E = list(itertools.combinations(range(m), 2)); rnd.shuffle(E); L = list(L)
    for e in E:
        s = frozenset(e)
        if rnd.random() < .5 and all(len(s & l) < 2 for l in L) and valid_add(L, s): L.append(s)
    return m, L
def run(m, L, W, D, ps, rule, E):
    subprocess.run([sys.executable, '../encode_pts.py', *map(str, (m, L, W, D)), ps, tmp, '--gamma'] + (['--amin', rule] if rule else []), check=True)
    t = open(tmp).read().split('\n', 1); _, _, v, c = t[0].split(); pr = list(itertools.combinations(range(m), 2))
    open(tmp, 'w').write(f'p cnf {v} {int(c) + len(pr)}\n{t[1]}' + ''.join(f'{k if q in E else -k} 0\n' for k, q in enumerate(pr, 1)))
    rc = subprocess.run([CAD, '-q', tmp], stdout=subprocess.DEVNULL).returncode; assert rc in (10, 20); return rc == 10
bad = n = 0; used = {}
for rep in range(reps):
    for m, L in [gq_plus(17), gq_plus(18), gq_plus(19), cyc(18), cyc(19), densify(*cyc(19)), grid(18, 3), densify(*grid(18, 3)), rand(17), rand(18), rand(19)]:
        assert valid(L); at = [[l for l in L if v in l] for v in range(m)]; w = [sum(len(l) - 1 for l in a) for a in at]; D = max(w)
        ab = [(sum(len(l) > 2 for l in a), sum(len(l) == 2 for l in a)) for a in at]
        good, viol = [], []
        for r in ('3:5', '2:6', '3:3+2:8', '3:3', '2:8', '1:3', '2:3', '1:6'):
            (good if all(a >= int(x[0]) or b >= int(x[2]) for a, b in ab for x in r.split('+')) else viol).append(r)
        p0 = rnd.choice([v for v in range(m) if w[v] == D]); th = at[p0][:]; rnd.shuffle(th); th.sort(key=len, reverse=True)
        o = [p0]; bl = []
        for l in th: q = [x for x in l if x != p0]; rnd.shuffle(q); bl.append(list(range(len(o), len(o) + len(q)))); o += q
        z = [v for v in range(m) if v not in o]; rnd.shuffle(z); o += z; pos = {v: i for i, v in enumerate(o)}
        E = {tuple(sorted((pos[x], pos[y]))) for l in L for x, y in itertools.combinations(l, 2)}
        H = [list(zip(*[(i, j)])) for B in bl + [list(range(D + 1, m))] for i, j in itertools.combinations(B, 2)]
        H += [[A, B[r:] + B[:r]] for A, B in itertools.combinations(bl, 2) if len(A) == len(B) for r in range(len(A))]
        pr = list(itertools.combinations(range(m), 2)); go = True
        while go:
            go = False
            for A, B in H:
                f = list(range(m))
                for x, y in zip(A, B): f[x] = y; f[y] = x
                g = {tuple(sorted((f[i], f[j]))) for i, j in E}
                if [q in g for q in pr] > [q in E for q in pr]: E = g; go = True
        ps = '-'.join(str(len(l) - 1) for l in th); l0 = len(L); x0 = sum(len(l) - 2 for l in L)
        T = [(l0, x0, r, True) for r in [''] + rnd.sample(good, min(3, len(good)))] + [(l0 + 1, x0, '', False), (l0, x0 + 1, '', False)] + [(l0, x0, r, False) for r in viol[:1]]
        for a, b, r, e in T:
            s = run(m, a, b, D, ps, r, E); n += 1; used[r, e] = used.get((r, e), 0) + 1
            if s != e: bad += 1; print('MISMATCH', m, a, b, D, ps, r, 'expected', e, flush=True)
os.remove(tmp); print('planted runs', n, 'mismatches', bad, used)
