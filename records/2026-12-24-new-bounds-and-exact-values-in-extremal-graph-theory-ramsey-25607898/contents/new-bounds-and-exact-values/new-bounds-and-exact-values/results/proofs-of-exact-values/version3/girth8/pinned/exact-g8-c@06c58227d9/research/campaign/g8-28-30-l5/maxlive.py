#!/usr/bin/env python3
"""maxlive.py AUDIT DIR m n e PAIR run JOBS | check | plant SEED COUNT : the audit thread's two-sided largest-root method (MAXROOT.md, "Two sets") with one more kind of step.  Proof in MAXLIVE.md.
AUDIT = folder research/campaign/audit/lp-referee of claude/exact-audit (its maxtwo.py, maxroot.py and maxsat.py are used unchanged).  Only for pairs in which all degrees are 3 or 4.
State: L = (side, type) that may still occur.  Steps: S and P as in maxtwo.py, and
 (Q) v = (s,T) with the largest w of its side in L_k (the state after the first k steps, k <= the number of steps so far), the CNF maxsat.cnf2 for root type T PLUS 'every vertex has a type in L_k' is
     verified unsatisfiable: drop v.
Files in the working folder: maxlive_m_n_e_PAIR.json (steps), maxlive_m_n_e_PAIR.csv (side;type;k;CNF sha256;proof sha256;bytes;verdict;seconds)."""
import os, sys, time, json, hashlib, itertools, threading
from collections import Counter
if not __debug__: sys.exit('run without -O: every check in this file is an assert')
A = sys.argv; AUD = os.path.abspath(A[1]); PLANT = A[2] == 'plant'


def live(F, X, deg, four, LO, LX):
    """add: every own vertex (row of X) has a type in LO, every opposite vertex (column of X) a type in LX.
    deg[i] in {3,4}: degrees of the rows of X; four[j]: literal (or True/False) for 'column j has degree 4' (all column degrees are 3 or 4)."""
    M, N = len(X), len(X[0]); assert set(deg) <= {3, 4}; new, add = F.new, F.add
    one = new(); add(one); fo = [one if g is True else -one if g is False else g for g in four]

    def counter(l, cap):                                # c[q] <-> at least q+1 of l are true, q < cap (cap >= 1)
        prev = [-one] * cap
        for x in l:
            cur = []
            for q in range(cap):
                s, a, b = new(), prev[q], one if q == 0 else prev[q - 1]
                add(-a, s); add(-x, -b, s); add(-s, a, x); add(-s, a, b); cur.append(s)
            prev = cur
        return prev
    exact = lambda c, q: ([c[q - 1]] if q else []) + ([-c[q]] if q < len(c) else [])

    def land(*l):                                       # z <-> and of l
        z = new()
        for x in l: add(-z, x)
        add(z, *[-x for x in l]); return z
    three = [i for i in range(M) if deg[i] == 3]
    n3 = [counter([X[i][j] for i in three], 4) for j in range(N)]                                   # number of degree-3 rows on column j
    n4 = [counter([land(X[i][j], fo[j]) for j in range(N)], deg[i]) for i in range(M)]              # number of degree-4 columns on row i
    ccat = [{(k, a): land(fo[j] if k == 4 else -fo[j], *exact(n3[j], a)) for k in (3, 4) for a in range(k + 1)} for j in range(N)]
    rcat = [{(deg[i], a): land(*exact(n4[i], a)) for a in range(deg[i] + 1)} for i in range(M)]

    def side(v, cells, types, cond):                    # cells: (incidence literal, categories of the other end)
        L = {}
        for x, cat in cells:
            for c, z in cat.items(): L.setdefault(c, []).append((x, z))
        need = {c: max((t[c] for t, _ in types), default=0) for c in L}
        cnt = {c: counter([land(x, z) for x, z in L[c]], need[c]) for c in L if need[c]}; sel = []
        for t, g in types:
            if any(c not in cnt for c in t): continue
            z = new(); sel.append(z)
            for c, q in t.items(): add(-z, cnt[c][q - 1])
            if g is not None: add(-z, g)
        add(*sel)
    for i in range(M):                                  # element (k,q) of a row type: a column of degree k whose OTHER rows have degrees q
        side(i, [(X[i][j], ccat[j]) for j in range(N)], [(Counter((k, sum(x == 3 for x in q) + (deg[i] == 3)) for k, q in T), None) for T in LO if len(T) == deg[i]], None)
    for j in range(N):
        side(j, [(X[i][j], rcat[i]) for i in range(M)], [(Counter((k, sum(x == 4 for x in q) + (len(T) == 4)) for k, q in T), fo[j] if len(T) == 4 else -fo[j]) for T in LX], None)


def typ(G):
    """types of the rows and of the columns of a 0/1 matrix"""
    out = []
    for B in (G, [list(z) for z in zip(*G)]):
        r = list(map(sum, B)); c = [sum(z) for z in zip(*B)]
        out.append([tuple(sorted((c[j], tuple(sorted(r[h] for h in range(len(B)) if h != i and B[h][j]))) for j in range(len(c)) if B[i][j])) for i in range(len(B))])
    return out


if PLANT:                                               # live() alone on fully fixed matrices: satisfiable if and only if every type is in the lists
    import random; sys.path.insert(0, AUD + '/..'); import aenc; from pysat.solvers import Cadical153
    rnd = random.Random(int(A[3])); st = Counter()
    while st['matrices'] < int(A[4]):
        M, N = rnd.randint(5, 14), rnd.randint(5, 14); G = [[0] * N for _ in range(M)]
        for _ in range(4000):                           # random matrix with all line sums 3 or 4 (girth plays no role in live())
            i, j = rnd.randrange(M), rnd.randrange(N); r, c = sum(G[i]), sum(w[j] for w in G)
            if G[i][j]:
                if r > 4 or c > 4 or (r > 3 and c > 3 and rnd.random() < .3): G[i][j] = 0
            elif r < 3 or c < 3 or (r < 4 and c < 4 and rnd.random() < .3): G[i][j] = 1
        deg = list(map(sum, G)); cd = [sum(z) for z in zip(*G)]
        if not set(deg) | set(cd) <= {3, 4}: continue
        st['matrices'] += 1; tr, tc = map(set, typ(G)); pool = [T for d in (3, 4) for T in itertools.combinations_with_replacement([(k, q) for k in (3, 4) for q in itertools.combinations_with_replacement((3, 4), k - 1)], d)]

        def sat(LO, LX):
            F = aenc.CNF(); X = [[F.new() for _ in range(N)] for _ in range(M)]; f = [F.new() for _ in range(N)]
            for i in range(M):
                for j in range(N): F.add(X[i][j] if G[i][j] else -X[i][j])
            for j in range(N): F.add(f[j] if cd[j] == 4 else -f[j])
            live(F, X, deg, f, LO, LX)
            with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: return s.solve()
        ex = lambda t: t | set(rnd.sample(pool, 20)); st['accepted, all types listed'] += sat(tr, tc); st['accepted, more types listed'] += sat(ex(tr), ex(tc))
        a = rnd.choice(sorted(tr)); b = rnd.choice(sorted(tc)); st['rejected, one row type missing'] += not sat(ex(tr) - {a}, tc); st['rejected, one column type missing'] += not sat(tr, ex(tc) - {b})
    print(dict(st)); sys.exit()

MODE = A[7:]; LIVE = live; sys.argv = ['maxtwo.py', *A[2:7]]; __file__ = AUD + '/maxtwo.py'
exec(open(__file__).read().split("\nout=f'maxtwo_")[0])
assert live is LIVE; assert set(R) | set(C) <= {3, 4} and not SYM; FJ, FC = f'maxlive_{t}_{PK}.json', f'maxlive_{t}_{PK}.csv'; ALL = frozenset(L)


def Q(v, K):
    """CNF of step Q for the state K"""
    T = pt(v[1]); s = SD[v[0]]; assert v in K and w(v) == max(w(u) for u in K if u[0] == v[0])
    F, X, deg = cnf2(R, C, s, len(T), T, e)
    if F.cl and () not in F.cl: live(F, X, deg, [F.cols[j].ge(4) for j in range(len(X[0]))], [pt(f) for a, f in sorted(K) if a == v[0]], [pt(f) for a, f in sorted(K) if a != v[0]])
    return F, X


def ledger(): return {(r[0], r[1], int(r[2])): r for r in (l.strip().split(';') for l in (open(FC) if os.path.exists(FC) else [])) if r[6] == 's VERIFIED UNSAT'}


if MODE[0] == 'check':
    J = json.load(open(FJ)); assert [J['R'], J['C']] == [R, C]; led = ledger(); hist = [frozenset(L)]
    for s0, f, kind, y in J['steps']:
        v = (s0, f); assert v in L
        if kind == 'S': assert S(v) and sat[v] == y
        elif kind == 'P': assert exact(v, y)
        else:
            assert kind == 'Q'; k, h0 = y; assert 0 <= k < len(hist) and led[s0, f, k][3] == h0 == hashlib.sha256(Q(v, hist[k])[0].text().encode()).hexdigest()
        drop(v); hist.append(frozenset(L))
    print(t, 'pair', PK, 'replay: steps', len(J['steps']), dict(Counter(x[2] for x in J['steps'])), 'PASS' if over() else 'OPEN'); sys.exit()

steps = []; hist = [frozenset(L)]; tried = {}; run = {}; lock = threading.Condition()
if os.path.exists(FJ):
    for q in json.load(open(FJ))['steps']: steps.append(q); drop((q[0], q[1])); hist.append(frozenset(L))


def do(v, kind, y): steps.append([*v, kind, y]); drop(v); hist.append(frozenset(L)); json.dump(dict(R=R, C=C, steps=steps), open(FJ + '.tmp', 'w')); os.replace(FJ + '.tmp', FJ)


def lp():
    """rounds of steps S and P until nothing changes; the lock is held"""
    while not over():
        v = next((v for v in sorted(L) if w(v) == top(v[0]) and v in sat), None)
        if v: assert S(v); do(v, 'S', sat[v]); continue
        k0 = len(L)
        for v in sorted(L, key=lambda v: (-w(v), v)):
            if v in L and not over():
                y = cert(v)
                if y: assert exact(v, y); do(v, 'P', y)
        if len(L) == k0: break
    print(time.strftime('%H:%M:%S'), 'left', Counter(a for a, _ in L), 'top', [(s, top(s), sum(1 for v in L if v[0] == s and w(v) == top(s))) for s in SD], flush=True)


LIM = [30, 120, 600, 3600]; SIDES = os.environ.get('SIDES', 'row,col').split(',')


def pick():
    """a type of largest w, not running; the lowest limit first, a new attempt at the same limit only after the state has shrunk"""
    c = [(tried.get(v, (0, 0))[0], w(v), v) for v in sorted(L) if v[0] in SIDES and w(v) == top(v[0]) and v not in run and tried.get(v, (0, 0))[0] < len(LIM)]
    return min(c)[2] if c else None


def work():
    while True:
        with lock:
            while True:
                if over(): return
                v = pick()
                if v: break
                if not run: return
                lock.wait()
            lv = tried.get(v, (0, 0))[0]; k = len(steps); run[v] = k; F, X = Q(v, hist[k])
        r = drive.solve(F, LIM[lv])
        with lock:
            del run[v]; print(time.strftime('%H:%M:%S'), *v, 'w', w(v), 'state', k, 'limit', LIM[lv], r['status'], r.get('verdict', ''), r['solve_s'], flush=True)
            if r['status'] == 'SAT': print('SAT!', acheck.check_matrix([[int(x in r['model']) for x in row] for row in X], 'g8'), flush=True)
            if r['status'] == 'UNSAT' and r['verdict'] == 's VERIFIED UNSAT':
                open(FC, 'a').write(';'.join(map(str, [*v, k, r['cnf_sha'], r['proof_sha'], r['proof_bytes'], r['verdict'], r['solve_s']])) + '\n')
                if v in L: do(v, 'Q', [k, r['cnf_sha']]); lp()
            else: tried[v] = (lv + 1, k)
            lock.notify_all()


lp(); th = [threading.Thread(target=work) for _ in range(int(MODE[1]))]; [x.start() for x in th]; [x.join() for x in th]
print('end', 'PASS' if over() else 'OPEN', 'steps', len(steps), 'left', len(L), flush=True)
