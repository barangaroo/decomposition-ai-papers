#!/usr/bin/env python3
"""compare.py m SYSDIR ENCODER maxjobs seed [part nparts] : per case (L,W,rules,D,parts), CNF SAT <=> brute-force existence.
All D in 1..m-1 and all partitions are tested (also D below the cover range). (L,W): the whole Pareto frontier of
(lines, excess), each frontier point also with L+1 and with W+1, plus some slack points. Encoder is used only through its CLI."""
import itertools, os, pickle, random, subprocess, sys, collections
m = int(sys.argv[1]); SD = sys.argv[2]; ENC = sys.argv[3]; N = int(sys.argv[4]); rnd = random.Random(int(sys.argv[5]))
CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'; tmp = f'{SD}/t{os.getpid()}.cnf'
def parts(n, mx):
    if n == 0: yield (); return
    for a in range(min(n, mx), 0, -1):
        for r in parts(n - a, a): yield (a,) + r
info = []
for S in pickle.load(open(f'{SD}/sys{m}.pkl', 'rb')):
    at = [[len(l) for l in S if v in l] for v in range(m)]; w = [sum(s - 1 for s in a) for a in at]; D = max(w)
    piv = {tuple(sorted((s - 1 for s in at[v]), reverse=True)) for v in range(m) if w[v] == D}
    ab = {(sum(s > 2 for s in a), a.count(2)) for a in at}
    info.append((len(S), sum(len(l) - 2 for l in S), D, piv, ab))
LW = {(i[0], i[1]) for i in info}
front = {(l, w) for l, w in LW if not any((x, y) != (l, w) and x >= l and y >= w for x, y in LW)}
pts = set(front) | {(l + 1, w) for l, w in front} | {(l, w + 1) for l, w in front} | {(max(1, l - 1), max(0, w - 1)) for l, w in front} | {(3, 1), (4, 2), (m, 0)}
rules = ['', '1:1', '1:2', '1:3', '1:4', '2:1', '2:2', '2:3', '3:1', '3:2', '1:4+2:1', '1:3+2:2', '2:2+3:1']
cases = []; tot = collections.Counter()
for (L, W), r in itertools.product(sorted(pts), rules):
    R = [tuple(map(int, x.split(':'))) for x in r.split('+') if x]
    if any(max(a, b) > m - 1 for a, b in R): continue
    ok = set()
    for l, w, D, piv, ab in info:
        if l >= L and w >= W and all(a >= A or b >= B for a, b in ab for A, B in R): ok |= {(D, p) for p in piv}
    for D in range(1, m):
        for p in parts(D, D): cases.append((L, W, r, D, p, (D, p) in ok))
sat = [c for c in cases if c[5]]; uns = [c for c in cases if not c[5]]
print('m', m, 'systems', len(info), 'frontier', sorted(front), 'all cases', len(cases), 'expected SAT', len(sat), flush=True)
rnd.shuffle(sat); rnd.shuffle(uns)
# rule-violating pivots are a large easy class: half of the UNSAT budget goes to pivots obeying the rules
def obey(c): return all(sum(x > 1 for x in c[4]) >= int(x.split(':')[0]) or c[4].count(1) >= int(x.split(':')[1]) for x in c[2].split('+') if x)
hard = [c for c in uns if obey(c)]; easy = [c for c in uns if not obey(c)]
todo = sat[:N // 2]; k = N - len(todo); h = hard[:max(k * 3 // 4, k - len(easy))]; todo += h + easy[:k - len(h)]; rnd.shuffle(todo); bad = 0
for i, (L, W, r, D, p, e) in enumerate(todo):
    subprocess.run([sys.executable, ENC, *map(str, (m, L, W, D)), '-'.join(map(str, p)), tmp, '--gamma'] + (['--amin', r] if r else []), check=True)
    rc = subprocess.run([CAD, '-q', tmp], stdout=subprocess.DEVNULL).returncode; assert rc in (10, 20)
    tot[(e, rc, 'rule' if r else 'norule')] += 1
    if (rc == 10) != e: bad += 1; print('MISMATCH', L, W, r, D, p, 'brute', e, 'rc', rc, flush=True)
os.remove(tmp); print('m', m, 'run', len(todo), 'mismatches', bad, 'false-UNSAT', sum(v for k, v in tot.items() if k[0] and k[1] == 20), dict(tot), flush=True)
