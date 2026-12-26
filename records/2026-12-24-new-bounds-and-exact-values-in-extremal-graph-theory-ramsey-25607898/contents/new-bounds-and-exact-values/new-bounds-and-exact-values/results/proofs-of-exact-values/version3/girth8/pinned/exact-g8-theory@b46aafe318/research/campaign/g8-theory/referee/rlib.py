"""Referee library.  Independent of prof/penc/climb except where those are the object under test (load())."""
import sys, os, random, itertools, types, csv
from functools import lru_cache
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); SRC = os.path.dirname(HERE)
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def load(mut=()):
    """fresh copies of prof and penc from source, with textual mutations [(file, old, new)] (each must occur exactly once)"""
    src = {n: open(os.environ.get('REFSRC', SRC) + f'/{n}.py').read() for n in ('prof', 'penc')}
    for f, o, n in mut:
        assert src[f].count(o) == 1, (f, o, src[f].count(o)); src[f] = src[f].replace(o, n)
    P = types.ModuleType('prof'); exec(compile(src['prof'], 'prof_t', 'exec'), P.__dict__)
    E = types.ModuleType('penc'); s = src['penc'].replace('import prof as P', ''); E.__dict__['P'] = P
    exec(compile(s, 'penc_t', 'exec'), E.__dict__); return P, E
# ---------- graphs: list of row bitmasks over columns, sizes (M,N)
def cols_of(rows, N): return [sum(1 << i for i, r in enumerate(rows) if r >> j & 1) for j in range(N)]
def bits(x):
    o = []
    while x: l = x & -x; o.append(l.bit_length() - 1); x ^= l
    return o
def girth8(rows, N):
    """BFS-free definition check: no two rows share 2 columns; no 3 rows pairwise joined by 3 different columns"""
    M = len(rows)
    for i in range(M):
        for k in range(i):
            if bin(rows[i] & rows[k]).count('1') > 1: return False
    for i, j, k in itertools.combinations(range(M), 3):
        x, y, z = rows[i] & rows[j], rows[j] & rows[k], rows[i] & rows[k]
        if x and y and z and not (x == y == z): return False
    return True
def addable(rows, cols, i, j):
    """edge (i,j) absent; adding keeps girth>=8 iff dist(i,j) > 5"""
    if rows[i] >> j & 1: return False
    R = 1 << i
    for _ in range(2):
        C = 0
        for r in bits(R): C |= rows[r]
        if C >> j & 1: return False
        for c in bits(C): R |= cols[c]
    C = 0
    for r in bits(R): C |= rows[r]
    return not C >> j & 1
def transpose(rows, N): return cols_of(rows, N)
def edges(rows): return sum(bin(r).count('1') for r in rows)
def inv(rows, N):
    """isomorphism invariant (colour refinement after individualising each vertex); only used to skip repeats"""
    M = len(rows); adj = [[M + j for j in bits(r)] for r in rows] + [bits(c) for c in cols_of(rows, N)]
    def ref(col):
        for _ in range(6): col = [hash((col[v], tuple(sorted(col[u] for u in adj[v])))) for v in range(M + N)]
        return col
    base = ref([0] * M + [1] * N); return hash(tuple(sorted(hash((base[v], tuple(sorted(ref([7 * base[u] + (u == v) for u in range(M + N)]))))) for v in range(M + N))))
# ---------- valid upper bounds
def star(): 
    @lru_cache(None)
    def U(m, n):
        if m > n: m, n = n, m
        if m <= 0: return 0
        return min(m * n, n + m * m // 4)
    return U
_tab = {}
def best_table(S=44):
    """true values: own_ex.json (own SAT, small cells); beyond that best lower bounds closed under monotonicity (exact_table.csv)"""
    if _tab: return _tab
    import json; own = {tuple(map(int, k.split(','))): v for k, v in json.load(open(HERE + '/own_ex.json')).items()}
    LB = {(int(r['m']), int(r['n'])): int(r['ex']) for r in csv.DictReader(open(SRC + '/../../results/bipartite-girth8-rect/exact_table.csv'))}
    for k, v in own.items(): assert LB.get(k, v) == v, (k, v, LB[k]); LB[k] = v
    g = lambda m, n: LB.get((min(m, n), max(m, n)), 0)
    for N in range(2, 2 * S):
        for m in range(1, N // 2 + 1): n = N - m; LB[m, n] = max(g(m, n), n if m == 1 else g(m - 1, n) + 1, g(m, n - 1) + 1)
    for N in range(2 * S - 1, 2, -1):
        for m in range(1, N // 2 + 1):
            n = N - m; e = g(m, n)
            if m > 1: LB[m - 1, n] = max(g(m - 1, n), e - e // m)
            if n > 1: LB[min(m, n - 1), max(m, n - 1)] = max(g(m, n - 1), e - e // n)
    assert all(LB[k] == v for k, v in own.items()); _tab.update(LB); return _tab
def T(m, n): return 0 if min(m, n) <= 0 else best_table()[min(m, n), max(m, n)]
def noisy(K, M, N, rng, p, mx):
    """symmetric valid bound >= T with random slack, keeping K > U(M-1,N), U(M,N-1)"""
    memo = {}
    def U(m, n):
        if m > n: m, n = n, m
        if m <= 0: return 0
        if (m, n) not in memo:
            u = T(m, n) + (rng.randint(1, mx) if rng.random() < p else 0)
            if (m, n) in ((min(M - 1, N), max(M - 1, N)), (min(M, N - 1), max(M, N - 1))): u = min(u, K - 1)
            memo[m, n] = u
        return memo[m, n]
    return U
# ---------- profile of a root, residual matrix
def wval(rows, cols, i):
    S = rows[i]
    for c in bits(rows[i]):
        for r in bits(cols[c]): S |= rows[r]
    return bin(S).count('1')
def roots(rows, cols, mode):
    deg = [bin(r).count('1') for r in rows]; w = [wval(rows, cols, i) for i in range(len(rows))]
    key = [(w[i],) if mode == 'w' else (deg[i], w[i]) for i in range(len(rows))]; m = max(key)
    return [i for i in range(len(rows)) if key[i] == m]
def residual(rows, cols, N, r, rng=None):
    """profile and (R x C) 0/1 residual matrix, in the order fixed by the README: branches decreasing, parents decreasing"""
    deg = [bin(x).count('1') for x in rows]; br = []
    for c in bits(rows[r]):
        L = sorted((x for x in bits(cols[c]) if x != r), key=lambda x: -deg[x]); br.append((tuple(deg[x] for x in L), L, c))
    br.sort(key=lambda z: (len(z[0]), z[0]), reverse=True)
    tree = {r}; oc = []
    for t, L, c in br:
        for x in L: tree.add(x); oc += [j for j in bits(rows[x]) if j != c]
    assert len(set(oc)) == len(oc)
    far = [j for j in range(N) if j not in oc and not rows[r] >> j & 1]; out = [i for i in range(len(rows)) if i not in tree]
    if rng: rng.shuffle(far); rng.shuffle(out)
    order = oc + far; assert len(order) == N - deg[r]
    return tuple(t for t, _, _ in br), [[rows[i] >> j & 1 for j in order] for i in out]
def ascend(prof, A):
    """climb in the group orbit to a matrix that no listed generator (nor any more general transposition) improves"""
    if not A: return A
    R = len(A); C = len(A[0]); gens = []; c = 0; bl = []
    for t in prof:
        g = []
        for d in t: g.append(list(range(c, c + d - 1))); c += d - 1
        bl.append(g)
    lev3 = c
    def sw(X, Y): p = list(range(C)); [(p.__setitem__(x, y), p.__setitem__(y, x)) for x, y in zip(X, Y)]; return p
    for g in bl:
        for k in g: gens += [sw([u], [v]) for u, v in itertools.combinations(k, 2)]
        gens += [sw(X, Y) for X, Y in itertools.combinations(g, 2) if len(X) == len(Y) and X]
    for x, y in itertools.combinations(range(len(prof)), 2):
        if prof[x] == prof[y] and any(bl[x]): gens.append(sw(sum(bl[x], []), sum(bl[y], [])))
    gens += [sw([u], [v]) for u, v in itertools.combinations(range(lev3, C), 2)]
    A = sorted(A, key=lambda r: (sum(r), r), reverse=True); ch = True
    while ch:
        ch = False
        for p in gens:
            # A o g with the rows kept in place: compare lexicographically (row degrees unchanged); then re-sort rows (never worse)
            B = [[r[p[j]] for j in range(C)] for r in A]; B = sorted(B, key=lambda r: (sum(r), r), reverse=True)
            if B > A: A = B; ch = True
    return A
class Checker:
    """membership + satisfiability under full assumption of the residual matrix"""
    def __init__(self, P, E, sym=True): self.P = P; self.E = E; self.sym = sym; self.n = 0; self.cnf = 0; self.stat = {}; self.c1 = {}; self.c2 = {}; self.c3 = {}; self.sp = self.sps = 0
    def check(self, rows, N, U, tagU, maxroots=2, rng=random, sides='rc', modes='dw', budget=None):
        """returns list of failures"""
        bad = []
        for side in sides:
            G, n = (rows, N) if side == 'r' else (transpose(rows, N), len(rows)); M = len(G); K = edges(G); cols = cols_of(G, n)
            a, b = K - U(M - 1, n), K - U(M, n - 1)
            if a < 1 or b < 1: continue
            for mode in modes:
                rt = roots(G, cols, mode); rng.shuffle(rt)
                key = (M, n, K, a, b, mode, tagU); fix = tagU in ('true', 'star')
                if fix and key in self.c1: Ls = self.c1[key]
                else:
                    w0, L = self.P.profiles(M, n, K, a, b, U, mode); Ls = set(L)
                    if fix: self.c1[key] = Ls
                for r in rt[:maxroots]:
                    self.n += 1; self.stat[side + mode] = self.stat.get(side + mode, 0) + 1
                    pr, A = residual(G, cols, n, r, rng)
                    if pr not in Ls: bad.append(('MISSING PROFILE', side, mode, M, n, K, a, b, tagU, pr, G)); continue
                    if fix and (key, pr) in self.c2: cl = self.c2[key, pr]
                    else:
                        top, cl = self.E.build(M, n, K, a, b, pr, U, mode, sym=self.sym)
                        if fix and len(self.c2) < 1500: self.c2[key, pr] = cl
                    if self.sym: A = ascend(pr, A)
                    C = n - len(pr); self.cnf += 1
                    asm = [(i * C + j + 1) * (1 if A[i][j] else -1) for i in range(len(A)) for j in range(C)]
                    with Solver('cadical153', bootstrap_with=cl) as S:
                        if not S.solve(assumptions=asm): bad.append(('CNF EXCLUDES REAL GRAPH', side, mode, M, n, K, a, b, tagU, pr, G))
                    if self.sym and hasattr(self.P, 'row_splits'):          # the case split by outside-row degrees
                        rd = tuple(sum(x) for x in A); self.sp += 1; sk = (key, pr)
                        if not (fix and sk in self.c3):
                            sp = self.P.row_splits(M, n, K, a, b, U, mode, pr)
                            if fix: self.c3[sk] = sp
                        else: sp = self.c3[sk]
                        if rd not in sp: bad.append(('MISSING ROW SPLIT', side, mode, M, n, K, a, b, tagU, pr, G)); continue
                        if rng.random() < .3:
                            top, cl = self.E.build(M, n, K, a, b, pr, U, mode, rd); self.sps += 1
                            with Solver('cadical153', bootstrap_with=cl) as S:
                                if not S.solve(assumptions=asm): bad.append(('SPLIT CNF EXCLUDES REAL GRAPH', side, mode, M, n, K, a, b, tagU, pr, G))
        return bad
# ---------- independent plain encoding
def plain(M, N, K, lex=True):
    X = lambda i, j: i * N + j + 1
    cl = []; top = M * N; s = {}
    for i, k in itertools.combinations(range(M), 2):
        for j in range(N): top += 1; s[i, k, j] = top; cl += [[-X(i, j), -X(k, j), top], [-top, X(i, j)], [-top, X(k, j)]]
        for j, h in itertools.combinations(range(N), 2): cl.append([-s[i, k, j], -s[i, k, h]])
    col = {}
    for i, k in itertools.combinations(range(M), 2):
        top += 1; col[i, k] = top; cl += [[-s[i, k, j], top] for j in range(N)]
    for i, j, k in itertools.combinations(range(M), 3):       # pairwise collinear -> all on one column
        for (x, y), z in (((i, j), k), ((i, k), j), ((j, k), i)):
            p, q = tuple(sorted((x, z))), tuple(sorted((y, z)))
            for h in range(N): cl.append([-s[x, y, h], -col[p], -col[q], X(z, h)])
    c = CardEnc.equals(lits=list(range(1, M * N + 1)), bound=K, top_id=top, encoding=EncType.totalizer); cl += c.clauses; top = max(top, c.nv)
    def lx(L1, L2):
        nonlocal top
        e = None
        for u, v in zip(L1, L2):
            q = [] if e is None else [-e]
            cl.append(q + [u, -v]); top += 1; cl.append(q + [-u, -v, top]); cl.append(q + [u, v, top]); e = top
    if lex:
        for i in range(M - 1): lx([X(i, j) for j in range(N)], [X(i + 1, j) for j in range(N)])
        for j in range(N - 1): lx([X(i, j) for i in range(M)], [X(i, j + 1) for i in range(M)])
    return cl
def plain_sat(M, N, K, lex=True, budget=0):
    with Solver('cadical153', bootstrap_with=plain(M, N, K, lex)) as S:
        r = S.solve(); 
        if not r: return None
        m = S.get_model(); return [sum(1 << j for j in range(N) if m[i * N + j] > 0) for i in range(M)]
# ---------- generators
def enum_all(M, N, K, cap=10 ** 9):
    """all girth>=8 graphs, M rows, N columns, exactly K edges (up to iso, dedupe by inv), columns added by decreasing degree"""
    lev = {0: [()]}; cur = [((0,) * M, (), M)]                 # (row collinearity-2-ball masks implicit), cols
    for j in range(N):
        left = N - j; nxt = {}
        for _, cs, last in cur:
            e = sum(bin(c).count('1') for c in cs); rows = cols_of(cs, M)
            near = []
            for i in range(M):
                R = 1 << i
                for _ in range(2):
                    for c in cs:
                        pass
                    Cc = [c for c in cs if c & R]; R2 = R
                    for c in Cc: R2 |= c
                    R = R2
                near.append(R)
            for d in range(min(last, M), 0, -1):
                if e + d * left < K: break
                if e + d + (left - 1) > K: continue
                def ext(S, start, k):
                    if k == 0: yield S; return
                    for i in range(start, M - k + 1):
                        if not near[i] & S: yield from ext(S | 1 << i, i + 1, k - 1)
                for S in ext(0, 0, d):
                    nc = cs + (S,); h = inv(nc, M)
                    if h not in nxt: nxt[h] = (None, nc, d)
                    if len(nxt) > cap: raise MemoryError
        cur = list(nxt.values())
    return [cols_of(cs, M) for _, cs, _ in cur if edges(cs) == K]
def walk(rows, N, rng, steps, K, kmax=3):
    """plateau walk: remove 1..kmax edges (sometimes a whole vertex), add random feasible edges; yields graphs with exactly K edges"""
    rows = list(rows); M = len(rows)
    for _ in range(steps):
        old = list(rows); E = [(i, j) for i in range(M) for j in bits(rows[i])]
        if rng.random() < .3:
            v = rng.randrange(M + N); rem = [e for e in E if (e[0] == v if v < M else e[1] == v - M)]
        else: rem = rng.sample(E, rng.randint(1, kmax))
        for i, j in rem: rows[i] &= ~(1 << j)
        cols = cols_of(rows, N); cand = [(i, j) for i in range(M) for j in range(N)]; rng.shuffle(cand)
        if rng.random() < .8: cand = [e for e in cand if e not in rem] + rem
        ne = edges(rows)
        for i, j in cand:
            if ne >= K: break
            if addable(rows, cols, i, j): rows[i] |= 1 << j; cols[j] |= 1 << i; ne += 1
        if ne < K: 
            if ne < K - 1 or rng.random() < .5: rows = old
        if edges(rows) == K: yield list(rows)
def shuffle(rows, N, rng):
    p = list(range(N)); rng.shuffle(p); r = [sum(1 << p[j] for j in bits(x)) for x in rows]; rng.shuffle(r); return r
