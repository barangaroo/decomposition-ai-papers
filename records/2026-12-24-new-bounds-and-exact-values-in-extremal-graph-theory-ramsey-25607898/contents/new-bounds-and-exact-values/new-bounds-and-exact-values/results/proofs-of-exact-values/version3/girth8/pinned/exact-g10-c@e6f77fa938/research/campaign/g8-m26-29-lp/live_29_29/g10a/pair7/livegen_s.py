#!/usr/bin/env python3
"""livegen.py AUDIT DIR m n e PAIR run JOBS LIMITS | check | count | plant SEED COUNT : two-sided method with live types in the CNF, for any degrees.  Proof in LIVEGEN.md.
AUDIT = a folder with the audit thread's lp-referee programs (429df03) and gaps_m_n_e.json; the ledgers and the proof are written to the current folder: live_m_n_e_PAIR.csv, live_m_n_e_PAIR.json.
Steps:  P  as in maxtwo.py;   R  v = (s,T) in L_k (any earlier state k, any w): the CNF maxsat.cnf2 for root T, with the ball limit of side s set to the largest w that L_k has on side s, plus
'every vertex has a type in L_k', is verified unsatisfiable: drop v.   End: some degree that occurs on a side has no type left on that side.
`live` is written independently of g8-c's maxlive.py (which allows degrees 3 and 4 only)."""
import os, sys, time, json, hashlib, itertools, threading
from collections import Counter
A = sys.argv; AUD = os.path.abspath(A[1]); CWD = os.getcwd()

def live(F, X, deg, eq, LO, LX):
    """rows of X: own vertices, deg[i] known; eq[j] = {k: literal or True/False 'column j has degree k'}, exactly one true.  LO, LX: lists of types ((k, (degrees of the other neighbours)), ..)."""
    M, N = len(X), len(X[0]); one = F.new(); F.add(one); lit = lambda g: one if g is True else -one if g is False else g; eq = [{k: lit(g) for k, g in q.items()} for q in eq]; memo = {}
    def conj(ls):                                      # z <-> all of ls
        ls = tuple(sorted(set(ls) - {one}))
        if not ls: return one
        if -one in ls: return -one
        if len(ls) == 1: return ls[0]
        if ls not in memo:
            z = memo[ls] = F.new(); F.add(z, *[-x for x in ls])
            for x in ls: F.add(-z, x)
        return memo[ls]
    def count(ls, cap):                                # c[q] <-> at least q+1 of ls
        ls = [x for x in ls if x != -one]; prev = [-one] * cap
        for x in ls:
            cur = []
            for q in range(cap):
                low = one if q == 0 else prev[q - 1]; s = F.new(); F.add(-prev[q], s); F.add(-x, -low, s); F.add(-s, prev[q], x); F.add(-s, prev[q], low); cur.append(s)
            prev = cur
        return prev
    ex = lambda c, q: ([c[q - 1]] if 0 < q <= len(c) else [-one] if q > len(c) else []) + ([-c[q]] if q < len(c) else [])
    DR = sorted(set(deg)); DC = sorted({k for q in eq for k in q}); K = max(DC)
    nr = [{d: count([X[i][j] for i in range(M) if deg[i] == d], min(K, deg.count(d))) for d in DR} for j in range(N)]         # rows of degree d on column j
    nc = [{k: count([conj((X[i][j], eq[j][k])) for j in range(N) if k in eq[j]], deg[i]) for k in DC} for i in range(M)]      # columns of degree k on row i
    ccat = lambda j, c: conj([eq[j].get(c[0], -one)] + [y for d in DR for y in ex(nr[j][d], c[1].count(d))])                  # column j has degree c[0] and rows of degrees c[1] on it
    rcat = lambda i, c: conj([y for k in DC for y in ex(nc[i][k], c[1].count(k))]) if deg[i] == c[0] else -one
    key = lambda T: Counter((k, tuple(sorted(q + (len(T),)))) for k, q in T)                                                 # category of a neighbour: its degree, the degrees of ALL its neighbours
    def one_of(cell, types, names=()):                           # types: (T, extra literal); some selector is true, a selector forces the numbers of neighbours of each category
        types = [(key(T), g) for T, g in types]; need = Counter()
        for t, _ in types:
            for c, q in t.items(): need[c] = max(need[c], q)
        cnt = {c: count(cell(c), q) for c, q in need.items()}; sel = []
        for t, g in types:
            z = F.new(); sel.append(z); F.add(-z, g)
            for c, q in t.items(): F.add(-z, cnt[c][q - 1])
        F.add(*sel); return dict(zip(names, sel))
    for i in range(M): one_of(lambda c: [conj((X[i][j], ccat(j, c))) for j in range(N)], [(T, one) for T in LO if len(T) == deg[i]])
    out = []
    for j in range(N): z = [T for T in LX if len(T) in eq[j]]; out.append(one_of(lambda c: [conj((X[i][j], rcat(i, c))) for i in range(M)], [(T, eq[j][len(T)]) for T in z], z))
    return out             # out[j][T]: selector 'column j has type T'

def typ(G):
    out = []
    for B in (G, [list(z) for z in zip(*G)]):
        r = list(map(sum, B)); c = [sum(z) for z in zip(*B)]; out.append([tuple(sorted((c[j], tuple(sorted(r[h] for h in range(len(B)) if h != i and B[h][j]))) for j in range(len(c)) if B[i][j])) for i in range(len(B))])
    return out

if A[2] == 'plant':         # live() on completely fixed random matrices, degrees 2..5: satisfiable exactly if every type that occurs is listed
    import random; sys.path.insert(0, AUD + '/..'); import aenc; from pysat.solvers import Cadical153
    rnd = random.Random(int(A[3])); st = Counter()
    while st['matrices'] < int(A[4]):
        M, N = rnd.randint(4, 12), rnd.randint(4, 12); p = rnd.uniform(.2, .5); B = [[int(rnd.random() < p) for _ in range(N)] for _ in range(M)]; deg = list(map(sum, B)); cd = [sum(z) for z in zip(*B)]
        if not set(deg) | set(cd) <= {2, 3, 4, 5}: continue
        st['matrices'] += 1; tr, tc = map(set, typ(B)); DR, DC = sorted(set(deg)), sorted(set(cd))
        rt = lambda own, far: tuple(sorted((lambda k: (k, tuple(sorted(rnd.choice(own) for _ in range(k - 1)))))(rnd.choice(far)) for _ in range(rnd.choice(own))))
        def sat(LO, LX):
            F = aenc.CNF(); X = [[F.new() for _ in range(N)] for _ in range(M)]; q = [{k: F.new() for k in DC} for _ in range(N)]
            for i in range(M):
                for j in range(N): F.add(X[i][j] if B[i][j] else -X[i][j])
            for j in range(N):
                for k in DC: F.add(q[j][k] if cd[j] == k else -q[j][k])
            live(F, X, deg, q, sorted(LO), sorted(LX))
            with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: return s.solve()
        er, ec = tr | {rt(DR, DC) for _ in range(25)}, tc | {rt(DC, DR) for _ in range(25)}; a, b = rnd.choice(sorted(tr)), rnd.choice(sorted(tc))
        st['accepted: exact lists'] += sat(tr, tc); st['accepted: longer lists'] += sat(er, ec); st['rejected: a row type missing'] += not sat(er - {a}, ec); st['rejected: a column type missing'] += not sat(er, ec - {b})
    print(dict(st)); sys.exit()

MODE = A[7:]; LIVE = live; D0 = os.path.abspath(A[2]); os.chdir(AUD); sys.argv = ['maxtwo.py', D0, *A[3:7]]; __file__ = AUD + '/maxtwo.py'
exec(open(__file__).read().split("\nout=f'maxtwo_")[0]); live = LIVE; os.chdir(CWD)
class TL(set):
    """the list of live types; with m = n, R = C and symmetric bounds a removal holds on both sides (transpose the graph; audit's MAXROOT.md, Ties)"""
    def discard(self, v):
        set.discard(self, v)
        if SYM: set.discard(self, ('col' if v[0] == 'row' else 'row', v[1]))
L = TL(L)
import inspect; src = open(AUD + '/maxsat.py').read(); src = src[src.index('def cnf2('):src.index("\nif __name__=='__main__':")]; assert src.count('w0=W(T)') == 1; exec(src.replace('def cnf2(', 'def cnf2w(').replace('w0=W(T)', 'w0=W0'))       # the audit's CNF with a given ball limit W0
FJ, FC = f'{CWD}/live_{t}_{PK}.json', f'{CWD}/live_{t}_{PK}.csv'; ALL = frozenset(L); DEG = [('row', d) for d in sorted(set(R))] + [('col', d) for d in sorted(set(C))]; size = {v: len(pt(v[1])) for v in ALL}
def finished(L): return any(all(not (v[0] == s and size[v] == d) for v in L) for s, d in DEG)
topw = lambda K, s: max(w(v) for v in K if v[0] == s)
def near(v, K, j):
    """step C: the live types that fit the j-th neighbour of the root v (degree, and degrees of its neighbours)"""
    T = pt(v[1]); k, q = T[j]; o = 'col' if v[0] == 'row' else 'row'; el = Counter(q); el[len(T)] += 1
    return [f for f in (pt(f) for a, f in sorted(K) if a == o) if len(f) == k and Counter(d for d, _ in f) == el]
def cubes(v, K):
    """step C: (a, b) = types of the neighbours 0 and 1 of the root; None = none of the types of near().  They cover everything: a is one of near(0) or none of them, and then the same for b"""
    A0, B0 = near(v, K, 0), near(v, K, 1); return [(None, '-')] + [(a, b) for a in A0 for b in B0 + [None]]
cname = lambda c: '|'.join('-' if x is None or x == '-' else fm(x) for x in c)
def cnfR(v, K, cube=None):
    """CNF of step R: root type v, state K; with a cube of step C if given"""
    global W0
    assert v in K; T = pt(v[1]); s = SD[v[0]]; W0 = topw(K, v[0]); F, X, deg = cnf2w(R, C, s, len(T), T, e); dc = sorted(set(R if s else C))
    if F.cl and () not in F.cl:
        def eq(j, k):
            a, b = F.cols[j].ge(k), F.cols[j].ge(k + 1)
            if a is False or b is True: return False
            if b is False: return a
            z = F.new(); F.add(-z, -b); F.add(z, b) if a is True else (F.add(-z, a), F.add(z, -a, b)); return z
        sel = live(F, X, list(deg), [{k: eq(j, k) for k in dc} for j in range(len(X[0]))], [pt(f) for a, f in sorted(K) if a == v[0]], [pt(f) for a, f in sorted(K) if a != v[0]])
        for j, x in enumerate(cube or ()):
            if x is None:
                for f in near(v, K, j): F.add(-sel[j][f])
            elif x != '-': F.add(sel[j][x])
    return F, X
FQ = f'{CWD}/live_{t}_{PK}_cubes.csv'
def cledger(): return {(r[0], r[1], int(r[2]), r[3]): r for r in (l.strip().split(';') for l in (open(FQ) if os.path.exists(FQ) else [])) if r[7] == 's VERIFIED UNSAT'}
def ledger(): return {(r[0], r[1], int(r[2])): r for r in (l.strip().split(';') for l in (open(FC) if os.path.exists(FC) else [])) if r[6] == 's VERIFIED UNSAT'}
def lp(L, steps, hist, until=1):
    """step P until nothing changes"""
    while not finished(L):
        k0 = len(L)
        for v in sorted(L, key=lambda v: (-w(v), v)):
            if finished(L): break
            if v not in L: continue         # removed meanwhile through transposition (found by the audit)
            y = cert(v)
            if y: assert exact(v, y); steps.append([*v, 'P', y]); L.discard(v); hist.append(frozenset(L))
        if len(L) == k0: break
show = lambda L: ' '.join('%s%d:%d' % (s, d, sum(v[0] == s and size[v] == d for v in L)) for s, d in DEG) + ' topw %s' % [topw(L, s) if any(v[0] == s for v in L) else None for s in SD]
if __name__ == '__main__':
    if MODE[0] == 'check':
        J = json.load(open(FJ)); assert [J['R'], J['C']] == [R, C]; led = ledger(); hist = [frozenset(L)]
        for s0, f, kind, y in J['steps']:
            v = (s0, f); assert v in L
            if kind == 'P': assert exact(v, y)
            elif kind == 'C':
                k = y; assert 0 <= k < len(hist); cl = cledger(); cs = cubes(v, hist[k]); assert cs
                for c in cs: assert cl[s0, f, k, cname(c)][4] == hashlib.sha256(cnfR(v, hist[k], c)[0].text().encode()).hexdigest()
            else: assert kind == 'R'; k, h0 = y; assert 0 <= k < len(hist) and led[s0, f, k][3] == h0 == hashlib.sha256(cnfR(v, hist[k])[0].text().encode()).hexdigest()
            L.discard(v); hist.append(frozenset(L))
        print(t, 'pair', PK, 'replay: steps', len(J['steps']), dict(Counter(x[2] for x in J['steps'])), 'PASS' if finished(L) else 'OPEN'); sys.exit()
    steps = []; hist = [frozenset(L)]
    if os.path.exists(FJ):
        for q in json.load(open(FJ))['steps']: steps.append(q); L.discard((q[0], q[1])); hist.append(frozenset(L))
    t0 = time.time(); lp(L, steps, hist); print(t, 'pair', PK, 'types', len(ALL), 'after LP', show(L), '%.0f s' % (time.time() - t0), flush=True)
    save = lambda: (json.dump(dict(R=R, C=C, steps=steps), open(FJ + '.tmp', 'w')), os.replace(FJ + '.tmp', FJ)); save()
    if MODE[0] == 'count': sys.exit()
    if MODE[0] == 'cube':       # cube JOBS LIMIT [TYPE ..]: step C for the live types of the class CLASS (default col2)
        J, lim = int(MODE[1]), int(MODE[2]); a = os.environ.get('CLASS', 'col2'); vs = [v for v in sorted(L) if (v[0], size[v]) == (a[:3], int(a[3:])) and (not MODE[3:] or v[1] in MODE[3:])]; lk = threading.Lock(); k = len(steps); K = hist[k]; cl = cledger()
        def go(q):
            v, c = q
            with lk: F, X = cnfR(v, K, c)
            r = drive.solve(F, lim)
            with lk:
                print(time.strftime('%H:%M:%S'), *v, 'CUBE', cname(c), r['status'], r['solve_s'], flush=True)
                if r['status'] == 'SAT': print('SAT!', acheck.check_matrix([[int(x in r['model']) for x in row] for row in X], 'g8'), flush=True)
                if r['status'] == 'UNSAT' and r['verdict'] == 's VERIFIED UNSAT': open(FQ, 'a').write(';'.join(map(str, [*v, k, cname(c), r['cnf_sha'], r['proof_sha'], r['proof_bytes'], r['verdict'], r['solve_s']])) + '\n')
        todo = [(v, c) for v in vs for c in cubes(v, K) if (*v, k, cname(c)) not in cl]; print(len(vs), 'types,', len(todo), 'cubes', flush=True)
        with ThreadPoolExecutor(J) as pool: list(pool.map(go, todo))
        cl = cledger()
        for v in vs:
            if all((*v, k, cname(c)) in cl for c in cubes(v, K)): steps.append([*v, 'C', k]); L.discard(v); hist.append(frozenset(L)); print('closed by cubes', *v, flush=True)
        lp(L, steps, hist); save(); print('end', 'PASS' if finished(L) else 'OPEN', 'steps', len(steps), show(L), flush=True); sys.exit()
    J, LIM = int(MODE[1]), list(map(int, MODE[2].split(','))); lock = threading.Condition(); busy = set(); tried = {}; new = 0; lastlp = time.time()
    CLS = [(a[:3], int(a[3:])) for a in os.environ['CLASS'].split(',')] if 'CLASS' in os.environ else None       # which roots to refute, e.g. col2 or row5,row4; default: the class with the fewest live types
    def pick():
        cl = CLS or [min(DEG, key=lambda q: sum(v[0] == q[0] and size[v] == q[1] for v in L))]
        c = [(tried.get(v, 0), -w(v), v) for v in L if (v[0], size[v]) in cl and v not in busy and tried.get(v, 0) < len(LIM)]; return min(c)[2] if c else None
    def work():
        global new, lastlp
        while True:
            with lock:
                while True:
                    if finished(L): return
                    v = pick()
                    if v: break
                    if not busy: return
                    lock.wait()
                busy.add(v); k = len(steps); lv = tried.get(v, 0); a = time.time(); F, X = cnfR(v, hist[k]); b = time.time() - a
            r = drive.solve(F, LIM[lv])
            with lock:
                busy.discard(v); print(time.strftime('%H:%M:%S'), *v, 'w', w(v), 'state', k, 'limit', LIM[lv], r['status'], r['solve_s'], 'build %.0f clauses %d' % (b, len(F.cl)), flush=True)
                if r['status'] == 'SAT': print('SAT!', acheck.check_matrix([[int(x in r['model']) for x in row] for row in X], 'g8'), flush=True)
                if r['status'] == 'UNSAT' and r['verdict'] == 's VERIFIED UNSAT':
                    open(FC, 'a').write(';'.join(map(str, [*v, k, r['cnf_sha'], r['proof_sha'], r['proof_bytes'], r['verdict'], r['solve_s']])) + '\n')
                    if v in L: steps.append([*v, 'R', [k, r['cnf_sha']]]); L.discard(v); hist.append(frozenset(L)); new += 1
                    if new >= int(os.environ.get('LPEVERY', '8')) and not finished(L): new = 0; lp(L, steps, hist); print('   LP:', show(L), flush=True)
                    save()
                else: tried[v] = lv + 1
                lock.notify_all()
    th = [threading.Thread(target=work) for _ in range(J)]; [x.start() for x in th]; [x.join() for x in th]
    if not finished(L): lp(L, steps, hist)
    save(); print('end', 'PASS' if finished(L) else 'OPEN', 'steps', len(steps), show(L), flush=True)
