#!/usr/bin/env python3
"""Second referee's independent checks (REFEREE2.md).  The mathematics is written from FILTERS.md / the docstrings, not from the code;
the authors' modules are imported only inside the functions that compare against them.
Usage: referee2_check.py plan | counting | card | enum m,n ... | balls | complete SEED COUNT LO HI [1] | refute m n D R ROOT [TLIM] [FROM:TO] | refctl SEED COUNT LO HI"""
import collections, functools, glob, itertools, os, random, re, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); BIN = HERE + '/../../f42-work/bin/cadical'
CERTS = HERE + '/../../results/bipartite-girth8-rect/certs/*.g6'
SCR = os.environ.get('SCR')
# ---------------------------------------------------------------- own basics
def plan():
    U, S = {}, {}
    for l in open(HERE + '/conditional/plan_full.txt'):
        h = re.match(r'\((\d+),(\d+)\)<=(\d+)', l); a, b, u = map(int, h.groups()); assert a <= b and (a, b) not in U; U[a, b] = u
        k = re.search(r'run_types.py (\d+) (\d+) (\d+) (\d+) --rowmin (\d+)', l)
        if k: S[a, b] = tuple(map(int, k.groups()))
    return U, S
def pt(s): return [int(a) for t in s.split(',') for a, b in [t.split('x')] for _ in range(int(b))]
def nm(v): c = collections.Counter(v); return ','.join('%dx%d' % (d, c[d]) for d in sorted(c, reverse=True))
def g6(path):
    b = [ord(c) - 63 for c in open(path).read().split()[0]]; N = b[0]; assert N < 63; b = b[1:]; adj = [set() for _ in range(N)]; k = 0
    for j in range(N):
        for i in range(j):
            if b[k // 6] >> (5 - k % 6) & 1: adj[i].add(j); adj[j].add(i)
            k += 1
    return adj
def girth_ok(adj):          # BFS from every vertex: no cycle of length < 8
    for s in range(len(adj)):
        d = {s: 0}; par = {s: None}; q = [s]
        for u in q:
            for v in adj[u]:
                if v == par[u]: continue
                if v in d:
                    if d[u] + d[v] + 1 < 8: return False
                else: d[v] = d[u] + 1; par[v] = u; q.append(v)
    return True
def sides(adj, m):
    col = {}; comp = []
    for s in range(len(adj)):
        if s in col: continue
        col[s] = 0; q = [s]
        for u in q:
            for v in adj[u]:
                if v in col: assert col[v] != col[u]
                else: col[v] = 1 - col[u]; q.append(v)
        comp.append(q)
    for ch in itertools.product((0, 1), repeat=len(comp)):
        A = [u for q, h in zip(comp, ch) for u in q if col[u] == h]
        if len(A) == m: return A, [u for u in range(len(adj)) if u not in set(A)]
def cadical(nv, cl, t=250):
    with tempfile.NamedTemporaryFile('w', suffix='.cnf', dir=SCR, delete=False) as f:
        f.write('p cnf %d %d\n' % (nv, len(cl))); f.writelines(' '.join(map(str, c)) + ' 0\n' for c in cl)
    r = subprocess.run([BIN, '-q', '-t', str(t), f.name], capture_output=True, text=True); os.remove(f.name)
    return {10: 'SAT', 20: 'UNSAT'}.get(r.returncode, 'UNKNOWN')
# ---------------------------------------------------------------- plan
def do_plan():
    U, S = plan(); U2 = lambda a, b: a + b - 1 if min(a, b) <= 2 else U[min(a, b), max(a, b)]; bad = 0
    # ex(1,b)=b, ex(2,b)=b+1 : both are a+b-1
    for (a, b), u in U.items():
        if (a, b) in S:
            m, n, e, cm, rm = S[a, b]; assert sorted((m, n)) == [a, b] and e == u + 1 and cm == max(0, e - U2(m, n - 1)) and rm == max(0, e - U2(m - 1, n)), (a, b, S[a, b])
        else:       # some deletion must prove it: e=u+1 edges, min degree on a side of size z is <= e//z
            e = u + 1; ok = [z for z, c in ((b, U2(a, b - 1)), (a, U2(a - 1, b))) if e - e // z > c]
            if not ok: print('no deletion proof', (a, b), u); bad += 1
    low = 0
    for p in glob.glob(CERTS):
        m, n, e = map(int, re.search(r'm(\d+)_n(\d+)_e(\d+)', p).groups()); g = g6(p); assert girth_ok(g) and sum(map(len, g)) == 2 * e; low += 1
        if (m, n) in U and U[m, n] < e: print('PLAN BOUND BELOW A REAL GRAPH', m, n, U[m, n], e); bad += 1
    print('plan', len(U), 'cells,', len(S), 'SAT steps; graphs compared', low, 'bad', bad)
    rows = open(HERE + '/conditional/deletions.csv').read().split('\n')[1:]; k = 0
    for l in rows:
        if not l: continue
        a, b, u, c, d, v = map(int, l.split(',')[:6]); e = u + 1; z = b if (c, d) != (a - 1, b) or (a, b - 1) == (c, d) else a
        opts = [z for z, t in ((b, tuple(sorted((a, b - 1)))), (a, (a - 1, b))) if t == (c, d)]
        q = [z for z in opts if 'on the %d-side has degree <= %d' % (z, e // z) in l and e - e // z > v]; assert q and U[a, b] == u and U[c, d] == v and '%d edges' % e in l, l; k += 1
    print('deletions.csv rows checked', k)
    # closure: everything the conditional cells use, traced down
    cells = [tuple(map(int, s.split(','))) for s in open(HERE + '/conditional/cells.txt').read().split()]
    dele = {tuple(map(int, l.split(',')[:2])) for l in rows if l}; ext = set(map(lambda t: tuple(map(int, t)), re.findall(r'ex\((\d+),(\d+)\)<=', open(HERE + '/conditional/external_inputs.txt').read())))
    for a, b in cells:
        m, n = S[a, b][:2]
        for s in range(5):
            for t in range(5):
                x = tuple(sorted((m - s, n - t)))
                if s + t and x not in dele and x not in ext and x not in cells: print('INPUT NOT COVERED', x, 'of', (a, b)); bad += 1
    print('inputs of', len(cells), 'cells all covered' if not bad else 'PROBLEM')
# ---------------------------------------------------------------- pairs: own enumeration
def parts(total, k, lo, hi):    # ascending generation
    if k == 0:
        if total == 0: yield ()
        return
    for x in range(lo, min(hi, total // k) + 1):
        for r in parts(total - x, k - 1, x, hi): yield (x,) + r
def lemma_ok(A, B):     # A, B ascending; a vertex of A of degree r reaches >= sum of r smallest (b-1) others, whose (deg-1) sum is >= the s smallest over A minus itself
    for r in set(A):
        s = sum(b - 1 for b in B[:r])
        if r > len(B) or s * (A[0] - 1) > len(B) - r: return False
    return True
def ident_ok(A, B, e):
    x = sorted(a - 1 for a in A for _ in range(a)); y = sorted((b - 1 for b in B for _ in range(b)), reverse=True); assert len(x) == len(y) == e
    return sum(p * q for p, q in zip(x, y)) <= len(A) * len(B) - e
def mypairs(m, n, e, U, K=4):
    ex = lambda a, b: U[min(a, b), max(a, b)]; out = set()
    Rs = [R for R in parts(e, m, max(1, e - ex(m - 1, n)), n)]
    for D in parts(e, n, max(1, e - ex(m, n - 1)), m):
        for R in Rs:
            if any(sum(R[:s]) + sum(D[:t]) < e - ex(m - s, n - t) for s in range(K + 1) for t in range(K + 1) if s + t): continue
            if lemma_ok(R, D) and lemma_ok(D, R) and ident_ok(R, D, e): out.add((nm(D), nm(R)))
    return out
def do_enum(cells):
    import pairs as PR
    from run_plan import load, job
    U, S = plan()
    for c in cells:
        m, n, e, cm, rm = S[tuple(map(int, c.split(',')))]; mine = mypairs(m, n, e, U); u, p = load(); th = [(nm(D), nm(R)) for D, R in PR.pairs(*job(*map(int, c.split(',')), u, p)[:5], u)]
        print('enum', c, (m, n, e), 'mine', len(mine), 'theirs', len(th), 'EQUAL' if mine == set(th) and len(set(th)) == len(th) else 'DIFFERENT', flush=True)
def do_counting():
    U, S = plan()
    for c in ((23, 31), (24, 32), (24, 33)):
        m, n, e = S[c][:3]; k = 0
        for D in parts(e, n, e - U[m, n - 1], m):
            for R in parts(e, m, e - U[m - 1, n], n):
                k += 1; assert not (lemma_ok(R, D) and lemma_ok(D, R)), (D, R)
        print('counting', c, 'e', e, 'candidate pairs', k, 'all violate F1')
# ---------------------------------------------------------------- balls: own level-by-level enumeration
def canon(t): return (t[0], tuple(sorted(canon(c) for c in t[1])))
def myballs(D, R, side, deg, L):
    avail = {'r': collections.Counter(R), 'c': collections.Counter(D)}
    def subsets(cnt, k):    # multisets of size k from counter
        ks = sorted(cnt)
        def go(i, k):
            if k == 0: yield (); return
            if i == len(ks): return
            for z in range(min(k, cnt[ks[i]]) + 1):
                for r in go(i + 1, k - z): yield (ks[i],) * z + r
        return go(0, k)
    def thaw(t, path, new):     # replace the node at path
        if not path: return (t[0], new)
        ch = list(t[1]); ch[path[0]] = thaw(ch[path[0]], path[1:], new); return (t[0], tuple(ch))
    def count(t, s, c):
        c[s, t[0]] += 1
        for x in t[1]: count(x, 'c' if s == 'r' else 'r', c)
        return c
    def at(t, d): return [()] if d == 0 else [(i,) + p for i, x in enumerate(t[1]) for p in at(x, d - 1)]
    def get(t, p): return t if not p else get(t[1][p[0]], p[1:])
    cur = {(deg, ())}
    for lev in range(L):
        opp = ('c' if side == 'r' else 'r') if lev % 2 == 0 else side; nxt = set()
        for t in cur:
            ps = at(t, lev); st = {t}
            for i, p in enumerate(ps):
                s2 = set()
                for x in st:
                    used = count(x, side, collections.Counter()); left = {d: avail[opp][d] - used[opp, d] for d in avail[opp] if d > 0 and avail[opp][d] > used[opp, d]}
                    node = get(x, p); k = node[0] - (lev > 0)
                    for sel in subsets(left, k): s2.add(thaw(x, p, tuple((d, ()) for d in sel)))
                st = s2
            nxt |= {canon(x) for x in st}
        cur = nxt
    return cur
def do_balls():
    import ball
    big = [('4x14,3x7', '3x25,2x1'), ('5x2,4x5,3x18', '4x9,3x16')]
    want = {(big[0], 'r', 2, 3), (big[1], 'c', 5, 3)}; rng = random.Random(5); todo = [(p, s, d, L) for p, s, d, L in want]
    U, S = plan()
    for p in big:
        for s, A in (('c', pt(p[0])), ('r', pt(p[1]))):
            for d in set(A):
                todo += [(p, s, d, L) for L in (2, 3) if (p, s, d, L) not in want and (L == 2 or d < 4)]
    for _ in range(25):     # random small sequences, many scarce classes, some with zero-degree vertices
        m, n = rng.randint(3, 8), rng.randint(3, 9)
        while True:
            D = [rng.choice([0, 1, 1, 2, 2, 3, 3, 4]) for _ in range(n)]; R = [rng.choice([0, 1, 2, 2, 3, 3, 4]) for _ in range(m)]
            if sum(D) == sum(R) and max(D) <= m and max(R) <= n: break
        s = rng.choice('rc'); todo.append(((nm(D), nm(R)), s, rng.choice(R if s == 'r' else D), rng.choice((2, 3))))
    for (Ds, Rs), s, d, L in todo:
        D, R = pt(Ds), pt(Rs); t0 = time.time(); th = ball.types(D, R, '%s%dd%d' % (s, d, L))[0]
        if len(th) > 60000: print('balls', Ds, Rs, s, d, L, 'theirs', len(th), 'SKIPPED (size)'); continue
        a = [canon(t) for t in th]; me = myballs(D, R, s, d, L)
        print('balls D', Ds, 'R', Rs, 'root %s%dd%d' % (s, d, L), 'mine', len(me), 'theirs', len(a), 'EQUAL' if set(a) == me and len(set(a)) == len(a) else 'DIFFERENT', '%.1fs' % (time.time() - t0), flush=True)
# ---------------------------------------------------------------- completeness on real graphs
def realball(adj, v, L):
    def sub(u, par, d): return (len(adj[u]), tuple(sorted(sub(w, u, d - 1) for w in adj[u] if w != par)) if d else ())
    return sub(v, None, L)
def place(M, m, n, R, D, fr, fc):
    """sort rows in fr / columns in fc lexicographically within classes until stable: must satisfy every imposed ordering"""
    while True:
        ch = False
        for i, k in zip(fr, fr[1:]):
            if R[i] == R[k] and M[i] < M[k]: M[i], M[k] = M[k], M[i]; ch = True
        for j, k in zip(fc, fc[1:]):
            if D[j] == D[k] and [M[i][j] for i in range(m)] < [M[i][k] for i in range(m)]:
                for i in range(m): M[i][j], M[i][k] = M[i][k], M[i][j]
                ch = True
        if not ch: return M
def label(adj, A, B, D, R, tree, side, v, L):
    """own relabelling: walk the author's tree and the graph in parallel, giving the first unused index of each class; returns row/col position maps"""
    free = {('r', d): [i for i, x in enumerate(R) if x == d] for d in set(R)}; free.update({('c', d): [i for i, x in enumerate(D) if x == d] for d in set(D)})
    pos = {}; lev = [(tree, v, None, side)]; pos[v] = free[side, len(adj[v])].pop(0)
    for dep in range(L):
        new = []
        for t, u, par, s in lev:
            o = 'c' if s == 'r' else 'r'; pool = [w for w in adj[u] if w != par]
            for c in t[1]:
                w = next(w for w in pool if realball_from(adj, w, u, L - dep - 1) == canon(c)); pool.remove(w); pos[w] = free[o, c[0]].pop(0); new.append((c, w, u, o))
            assert not pool
        lev = new
    ball = set(pos)
    for s, S in (('r', A), ('c', B)):
        for u in S:
            if u not in pos: pos[u] = free[s, len(adj[u])].pop(0)
    return pos, {pos[u] for u in A if u in ball}, {pos[u] for u in B if u in ball}
def realball_from(adj, u, par, d): return (len(adj[u]), tuple(sorted(realball_from(adj, w, u, d - 1) for w in adj[u] if w != par)) if d else ())
def do_complete(seed, cnt, lo, hi, chosen=0):
    """chosen=1: use only the root class that run_pairs.py would take (ball.choose)"""
    import ball, pairs as PR, encode_loc
    from pysat.solvers import Cadical153
    rng = random.Random(seed); F = [(p,) + tuple(map(int, re.search(r'm(\d+)_n(\d+)', p).groups())) for p in sorted(glob.glob(CERTS))]; F = [f for f in F if lo <= f[1] and f[2] <= hi]
    st = collections.Counter(); t0 = time.time()
    for it in range(cnt):
        p, m, n = rng.choice(F); adj = g6(p); A, B = sides(adj, m)
        if rng.random() < .5: A, B, m, n = B, A, n, m
        for u in range(len(adj)):
            if not adj[u]: break
        else: u = None
        if u is not None: continue
        E = [(u, w) for u in A for w in adj[u]]; rng.shuffle(E); k = rng.choice([0, 1, 2, 3, 5, 8, 12, 20])
        for u, w in E:
            if k and len(adj[u]) > 1 and len(adj[w]) > 1: adj[u].discard(w); adj[w].discard(u); k -= 1
        assert girth_ok(adj); R = sorted((len(adj[u]) for u in A), reverse=True); D = sorted((len(adj[u]) for u in B), reverse=True); e = sum(R)
        assert PR.f1(R, D) and PR.f1(D, R) and PR.f2(R, D, e), ('FILTER LOSES', D, R); assert lemma_ok(R[::-1], D[::-1]) and lemma_ok(D[::-1], R[::-1]) and ident_ok(R, D, e)
        # plain pair CNF, with this very graph as assumption
        def witness(cl, M):
            if any(not c for c in cl): return False
            s = Cadical153(bootstrap_with=cl); r = s.solve(assumptions=[(i * n + j + 1) * (1 if M[i][j] else -1) for i in range(m) for j in range(n)]); s.delete(); return r
        def matrix(pos):
            M = [[0] * n for _ in range(m)]
            for u in A:
                for w in adj[u]: M[pos[u]][pos[w]] = 1
            return M
        pos = {u: i for S in (A, B) for i, u in enumerate(sorted(S, key=lambda u: -len(adj[u])))}
        M = place(matrix(pos), m, n, R, D, list(range(m)), list(range(n))); nv, cl = encode_loc.build(m, n, D, 0, R)
        assert witness(cl, M), ('PAIR CNF LOSES', p, D, R); st['pair witness'] += 1
        if it % 4 == 0:
            r = cadical(nv, cl, 60); st['pair free ' + r] += 1; assert r != 'UNSAT', (D, R)
        nv, cl = encode_loc.build(m, n, D, rng.choice([0, 1, min(R)]), None)
        todo = [(s, L, rng.choice(A if s == 'r' else B)) for s, L in itertools.product('rc', (2, 3))]
        if chosen:
            cr = ball.choose(D, R)[1]; s, d, L = cr[0], *map(int, cr[1:].split('d')); todo = [(s, L, v) for v in (A if s == 'r' else B) if len(adj[v]) == d][:4]
        for s, L, v in todo:
            root = '%s%dd%d' % (s, len(adj[v]), L)
            try: T = ball.types(D, R, root, 40000)[0]
            except ball.TooMany: st['too many types, skipped'] += 1; continue
            rb = realball(adj, v, L); idx = [i for i, t in enumerate(T) if canon(t) == rb]; assert len(idx) == 1, ('BALL TYPE MISSING/DUPLICATE', p, D, R, root, idx)
            t = T[idx[0]]; un = ball.units(m, n, D, R, t, s, L); pos, ur, uc = label(adj, A, B, D, R, t, s, v, L); assert set(un[1]) == ur and set(un[2]) == uc
            M = place(matrix(pos), m, n, R, D, [i for i in range(m) if i not in ur], [j for j in range(n) if j not in uc])
            nv, cl = encode_loc.build(m, n, D, 0, R, True, un); assert witness(cl, M), ('BALL CNF LOSES', p, D, R, root, idx); st['ball witness %s d%d' % (s, L)] += 1; st['types scanned'] += len(T)
            if len(T) > 1: st['control: same graph in a wrong ball CNF, accepted'] += witness(encode_loc.build(m, n, D, 0, R, True, ball.units(m, n, D, R, T[idx[0] - 1], s, L))[1], M); st['control: tried'] += 1
            if rng.random() < .3:
                r = cadical(nv, cl, 30); st['ball free ' + r] += 1; assert r != 'UNSAT', (D, R, root)
        if time.time() - t0 > 270: break
    print('complete seed', seed, 'graphs', it + 1, 'sizes', lo, hi, dict(st), 'NO GRAPH LOST', flush=True)
# ---------------------------------------------------------------- pysat cardinality semantics, repeated literals included
def do_card():
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical153
    k = 0; rng = random.Random(1)
    cases = [(list(range(1, n + 1)), b, f) for n in range(1, 8) for b in range(n + 1) for f in ('atmost', 'atleast', 'equals')]
    for _ in range(150):
        w = [rng.randint(1, 4) for _ in range(rng.randint(2, 6))]; L = [i + 1 for i, x in enumerate(w) for _ in range(x)]; cases.append((L, rng.randint(0, len(L) - 1), 'atmost'))
    for L, b, f in cases:
        enc = EncType.seqcounter if f == 'equals' else EncType.totalizer if b > 0 or f == 'atleast' else EncType.pairwise
        if f == 'atmost' and b >= len(L) or f == 'atleast' and b == 0: continue
        n = max(L); c = getattr(CardEnc, f)(lits=L, bound=b, top_id=n + 3, encoding=enc); s = Cadical153(bootstrap_with=c.clauses + [[1, -1]])
        assert not any(n < abs(x) <= n + 3 for z in c.clauses for x in z)
        for a in itertools.product((0, 1), repeat=n):
            t = sum(a[x - 1] for x in L); ok = {'atmost': t <= b, 'atleast': t >= b, 'equals': t == b}[f]
            assert s.solve(assumptions=[i + 1 if a[i] else -i - 1 for i in range(n)]) == ok, (L, b, f, a); k += 1
        s.delete()
    print('card: assignments checked', k, 'exact')
# ---------------------------------------------------------------- independent refutation
def do_refute(m, n, D, R, root, tlim=250, onlyidx=None, quiet=False):
    """own encoder: COLUMN side meet variables, own ball enumeration and labelling, counters written here.  Symmetry is broken by the ball
    and by the lex order of the free rows and free columns of each class.  Bare solver answers, no proof check."""
    side, deg, L = re.match(r'([rc])(\d+)d(\d)', root).groups(); deg = int(deg); L = int(L)
    T = sorted(myballs(D, R, side, deg, L)); quiet or print('refute', nm(D), nm(R), root, len(T), 'balls', flush=True); res = collections.Counter(); t0 = time.time()
    x = lambda i, j: i * n + j + 1
    base = []; late = []; top = m * n; q = {}
    for a, b in itertools.combinations(range(n), 2):
        top += 1; q[a, b] = q[b, a] = top; ys = []
        for i in range(m):
            top += 1; ys.append(top); base += [[-top, x(i, a)], [-top, x(i, b)], [top, -x(i, a), -x(i, b)], [-top, q[a, b]]]
        base.append([-q[a, b]] + ys)
        for y, z in itertools.combinations(ys, 2): base.append([-y, -z])          # C4
        late += [(y, a, b, i) for i, y in enumerate(ys)]
    cl = base + [[-y, -q[a, c], -q[b, c], x(i, c)] for y, a, b, i in late for c in range(n) if c not in (a, b)]    # C6: a,b meet in row i, c meets both => c contains i
    def count(W, lo, hi):       # sum w*lit in [lo,hi] : unary counter s[k] <-> partial sum >= k (both directions)
        nonlocal top
        tot = sum(w for w, _ in W); cap = min(hi + 1, tot); prev = {}
        for w, l in W:
            cur = {}
            for k in range(1, cap + 1):
                top += 1; cur[k] = top; a = prev.get(k); b = True if k <= w else prev.get(k - w)
                if a: cl.append([-a, top])
                if b is True: cl.append([-l, top])
                elif b: cl.append([-l, -b, top])
                cl.append([-top, l] + ([a] if a else []))
                if b is not True: cl.append([-top] + ([a] if a else []) + ([b] if b else []))
            prev = cur
        if hi < tot: cl.append([-prev[hi + 1]])
        for k in range(1, lo + 1): cl.append([prev[k]] if k in prev else [])
    for j in range(n): count([(1, x(i, j)) for i in range(m)], D[j], D[j])
    for i in range(m): count([(1, x(i, j)) for j in range(n)], R[i], R[i])
    for w in range(n):
        W = [(D[j] - 1, q[w, j]) for j in range(n) if j != w and D[j] > 1]; count(W, 0, m - D[w])                  # dual lemma
        W = [(R[i] - 1, x(i, w)) for i in range(m) if R[i] > 1]; count(W, 0, (m - D[w]) // max(1, min(D) - 1)) if min(D) > 1 else None
    pr = {}
    for i, k in itertools.combinations(range(m), 2):
        top += 1; pr[i, k] = pr[k, i] = top; ys = []
        for j in range(n): cl.append([-x(i, j), -x(k, j), pr[i, k]]); top += 1; ys.append(top); cl += [[-top, x(i, j)], [-top, x(k, j)]]
        cl.append([-pr[i, k]] + ys)
    for i in range(m):
        count([(R[k] - 1, pr[i, k]) for k in range(m) if k != i and R[k] > 1], 0, n - R[i])                      # lemma for rows
        count([(1, pr[i, k]) for k in range(m) if k != i], sum(sorted(D)[:R[i]]) - R[i], m - 1)                  # rows met: sum of (c_j-1) over N(i)
    for idx, t in enumerate(T):
        if onlyidx is not None and idx not in onlyidx: continue
        top0, n0 = top, len(cl); free = {('r', d): [i for i in range(m) if R[i] == d] for d in set(R)}; free.update({('c', d): [j for j in range(n) if D[j] == d] for d in set(D)})
        ur, uc = set(), set()
        def rec(s, t, par, dep):
            v = free[s, t[0]].pop(0); (ur if s == 'r' else uc).add(v); nb = [] if par is None else [par]
            if dep:
                nb += [rec('c' if s == 'r' else 'r', c, v, dep - 1) for c in t[1]]; assert len(nb) == t[0]
                for w in range(n if s == 'r' else m): cl.append([(x(v, w) if s == 'r' else x(w, v)) * (1 if w in nb else -1)])
            return v
        rec(side, t, None, L)
        fr = [i for i in range(m) if i not in ur]; fc = [j for j in range(n) if j not in uc]
        LX = [([x(i, j) for j in range(n)], [x(k, j) for j in range(n)]) for i, k in zip(fr, fr[1:]) if R[i] == R[k]] + [([x(i, j) for i in range(m)], [x(i, k) for i in range(m)]) for j, k in zip(fc, fc[1:]) if D[j] == D[k]]
        for a, b in LX:
            eq = None
            for y, z in zip(a, b): p = [-eq] if eq else []; cl.append(p + [y, -z]); top += 1; cl += [p + [y, z, top], p + [-y, -z, top]]; eq = top
        r = cadical(top, cl, tlim); res[r] += 1
        if r != 'UNSAT' and not quiet: print('  idx', idx, r, t, flush=True)
        del cl[n0:]; top = top0
        if not quiet: print('  ball', idx, r, '%.1f' % (time.time() - t0), flush=True)
    quiet or print('refute', nm(D), nm(R), root, dict(res), '%.0fs' % (time.time() - t0), flush=True)
    return res
def do_refctl(seed, cnt, lo, hi):
    """control of do_refute: certificate graphs with random edges removed must be SAT at their own ball"""
    rng = random.Random(seed); F = [(p,) + tuple(map(int, re.search(r'm(\d+)_n(\d+)', p).groups())) for p in sorted(glob.glob(CERTS))]; F = [f for f in F if lo <= f[1] and f[2] <= hi]; st = collections.Counter()
    for _ in range(cnt):
        p, m, n = rng.choice(F); g = g6(p); A, B = sides(g, m); k = rng.choice([0, 0, 1, 2, 4])
        if rng.random() < .5: A, B, m, n = B, A, n, m
        for u, w in rng.sample([(u, w) for u in A for w in g[u]], k):
            if len(g[u]) > 1 and len(g[w]) > 1: g[u].discard(w); g[w].discard(u)
        D = sorted((len(g[u]) for u in B), reverse=True); Q = sorted((len(g[u]) for u in A), reverse=True)
        if not (D[-1] and Q[-1]): continue
        s = rng.choice('rc'); L = rng.choice((2, 3)); v = min(A if s == 'r' else B, key=lambda u: len(g[u])); T = sorted(myballs(D, Q, s, len(g[v]), L))
        r = do_refute(m, n, D, Q, '%s%dd%d' % (s, len(g[v]), L), 30, [T.index(realball(g, v, L))], True); st.update(r); assert not r['UNSAT'], (p, D, Q)
    print('refute control', dict(st))
if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'plan': do_plan()
    elif a[0] == 'counting': do_counting()
    elif a[0] == 'card': do_card()
    elif a[0] == 'enum': do_enum(a[1:])
    elif a[0] == 'balls': do_balls()
    elif a[0] == 'complete': do_complete(*map(int, a[1:6]))
    elif a[0] == 'refctl': do_refctl(*map(int, a[1:5]))
    elif a[0] == 'refute': do_refute(int(a[1]), int(a[2]), pt(a[3]), pt(a[4]), a[5], int(a[6]) if len(a) > 6 else 250, range(*map(int, a[7].split(':'))) if len(a) > 7 else None)
