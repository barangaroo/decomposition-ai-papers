#!/usr/bin/env python3
"""Referee's own test of enc2.build (shares no code with validate2.py).
Key idea: SOUNDNESS.md uses U only through "every G-S has at most U edges".  So for a given G we may
feed build() the GRAPH-SPECIFIC bound U_G(a,b) = max edges of an induced a x b subgraph of G, which is
far tighter than ex(a,b) and drives every deletion rule on arbitrary graphs.
 rand  SEED SECONDS : random girth>=10 graphs, labelling computed from section 2, x fixed, must be SAT
 small MAXSUM       : all graphs (up to iso) of small cells: ex by exhaustive generation; SAT/UNSAT;
                      and the iso classes of ALL models of the CNF = all iso classes (weak U)"""
import collections, itertools, os, random, sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import enc2
from pysat.solvers import Cadical153

def far_enough(R, C, a, j):
    """row a, col j at distance >= 9 (so adding a-j keeps girth >= 10)"""
    seen = {a}; cols = set(); fr = [a]
    for _ in range(4):              # columns at distance 1,3,5,7
        nc = {c for r in fr for c in R[r]} - cols
        if j in nc: return False
        cols |= nc
        fr = {r for c in nc for r in C[c]} - seen
        seen |= fr
    return True

def rnd_graph(m, n, rng, stop, bias):
    R = [set() for _ in range(m)]; C = [set() for _ in range(n)]
    ed = [(a, j) for a in range(m) for j in range(n)]; rng.shuffle(ed)
    if bias:                        # force some big columns / rows first
        j0, a0 = rng.randrange(n), rng.randrange(m)
        ed.sort(key=lambda e: (e[1] != j0 or rng.random() < .3) and (bias < 2 or e[0] != a0 or rng.random() < .3))
    k = 0
    for a, j in ed:
        if k >= stop: break
        if j not in R[a] and far_enough(R, C, a, j):
            R[a].add(j); C[j].add(a); k += 1
    return R, C, k

def UG(R, C):
    """exact max #edges of induced (a,b) subgraph for the shapes build() asks (one side loses <= 1, or other intact)"""
    m, n = len(R), len(C); E = sum(map(len, R)); memo = {}
    dr = sorted(map(len, R)); dc = sorted(map(len, C))
    def f(a, b):
        s, t = m - a, n - b
        if s == 0: return E - sum(dc[:t])
        if t == 0: return E - sum(dr[:s])
        if s == 1:
            return max(E - len(R[v]) - sum(sorted(len(C[j]) - (v in C[j]) for j in range(n))[:t]) for v in range(m))
        if t == 1:
            return max(E - len(C[v]) - sum(sorted(len(R[a]) - (v in R[a]) for a in range(m))[:s]) for v in range(n))
        raise KeyError((a, b))
    def U(a, b):
        # build() sorts the pair, so the shape is ambiguous: take the max over valid readings
        if (a, b) not in memo:
            v = []
            for p, q in {(a, b), (b, a)}:
                if p <= m and q <= n:
                    try: v.append(f(p, q))
                    except KeyError: pass
            memo[a, b] = max(v)
        return memo[a, b]
    return U

def label(R, C, root):
    m, n = len(R), len(C)
    w = [sum(len(C[j]) - 1 for j in R[a]) for a in range(m)]
    if root == "w": r = max((a for a in range(m) if len(R[a]) >= 2), key=lambda a: (w[a], len(R[a])))
    else: r = max(range(m), key=lambda a: len(R[a]))
    cols = sorted(R[r], key=lambda j: -len(C[j])); rows = [r]
    for j in cols: rows += sorted(C[j] - {r}, key=lambda a: -len(R[a]))
    assert len(set(rows)) == len(rows)
    P = [c for a in rows[1:] for c in R[a] if c not in cols]; assert len(set(P)) == len(P)
    rc = P + [j for j in range(n) if j not in cols and j not in P]
    rr = [a for a in range(m) if a not in rows]
    D, s = len(cols), len(rows)
    X = lambda ro, co: [[int(j in R[a]) for j in co] for a in ro]
    while True:                    # each pass increases the row-major vector
        rr2 = sorted(rr, key=lambda a: [j in R[a] for j in cols + rc], reverse=True)
        rc2 = sorted(rc, key=lambda j: [a in C[j] for a in rows + rr2], reverse=True)
        if (rr2, rc2) == (rr, rc): return X(rows + rr, cols + rc)
        rr, rc = rr2, rc2

def solve(M, X=None):
    S = Cadical153(bootstrap_with=M.enc.clauses)
    a = [] if X is None else [v if X[i][j] else -v for i, r in enumerate(M.x) for j, v in enumerate(r)]
    r = S.solve(assumptions=a); S.delete(); return r

def rand(seed, secs):
    rng = random.Random(seed); t0 = time.time(); cnt = collections.Counter(); bad = 0
    while time.time() - t0 < secs:
        m, n = rng.randint(3, 13), rng.randint(3, 16)
        stop = rng.choice([999, 999, rng.randint(2, m + n)])
        R, C, E = rnd_graph(m, n, rng, stop, rng.choice([0, 1, 2]))
        if rng.random() < .3:      # add isolated vertices
            R.append(set()); m += 1
            if rng.random() < .5: C.append(set()); n += 1
        for flip in (0, 1):
            if flip: R, C, m, n = C, R, n, m
            U0 = UG(R, C); sl = rng.choice([0, 0, 0, 1, 2, 5])
            U = lambda a, b: U0(a, b) + sl
            prof = dict(sorted(collections.Counter(map(len, C)).items()))
            for pr in ([None, prof] if E > m else [None]):
                try:
                    if pr is not None and pr not in enc2.profiles(m, n, E, max(0, E - U(min(m, n-1), max(m, n-1)))):
                        print("PROFILE EXCLUDED", m, n, E, pr, R); bad += 1; continue
                    M = enc2.build(m, n, E, U, profile=pr)
                except (IndexError, ValueError, AssertionError) as e:
                    cnt["crash %s E<=n:%s" % (type(e).__name__, E <= n)] += 1; continue
                if M.trivial: print("TRIVIAL?!", R); bad += 1; continue
                ok = solve(M, label(R, C, M.root))
                iso = min(map(len, R + C)) == 0
                cnt["ok" if ok else "BAD"] += 1
                for k, v in dict(iso=iso, bigcol=max(map(len, C)) >= 4, rlo01=M.rlo < 2, rlo2=M.rlo >= 2, clo2=M.clo >= 2,
                                 prof=pr is not None, deg=M.root == "deg").items(): cnt[k] += v
                if not ok: bad += 1; print("FAIL", m, n, E, "slack", sl, pr, R, flush=True)
    print("rand seed", seed, dict(cnt), "bad", bad)

# ---------- exhaustive part ----------
def canon(rows, n):
    """canonical form of a set system on n points: individualisation-refinement, own code"""
    m = len(rows); adj = [[m + j for j in range(n) if r >> j & 1] for r in rows] + [[a for a in range(m) if rows[a] >> j & 1] for j in range(n)]
    def refine(col):
        while True:
            sig = [(col[v], tuple(sorted(col[u] for u in adj[v]))) for v in range(m + n)]
            ids = {s: i for i, s in enumerate(sorted(set(sig)))}
            new = [ids[s] for s in sig]
            if len(ids) == len(set(col)): return new
            col = new
    best = [None]
    def go(col):
        col = refine(col); cl = collections.defaultdict(list)
        for v, c in enumerate(col): cl[c].append(v)
        t = next((c for c in sorted(cl) if len(cl[c]) > 1 and adj[cl[c][0]]), None)
        if t is None:
            order = sorted(range(m + n), key=lambda v: (col[v], v)); pos = {v: i for i, v in enumerate(order)}
            f = tuple(sorted((pos[a], pos[u]) for a in range(m) for u in adj[a]))
            if best[0] is None or f < best[0]: best[0] = f
            return
        opts = cl[t]
        if len({tuple(adj[v]) for v in opts}) == 1: opts = opts[:1]   # twins
        for v in opts: go([2 * c + (u != v and c == t) for u, c in enumerate(col)])
    go([0] * m + [1] * n)
    return best[0]

def all_graphs(m, n):
    cur = {canon((), n): ()}
    for _ in range(m):
        new = {}
        for g in cur.values():
            R = [{j for j in range(n) if r >> j & 1} for r in g]
            C = [{a for a, r in enumerate(R) if j in r} for j in range(n)]
            comp = list(range(n))   # d[j][l] = column distance
            d = [[99] * n for _ in range(n)]
            for j in range(n):
                q = [j]; d[j][j] = 0
                for u in q:
                    for a in C[u]:
                        for l in R[a]:
                            if d[j][l] == 99: d[j][l] = d[j][u] + 2; q.append(l)
            for mask in range(1 << n):
                s = [j for j in range(n) if mask >> j & 1]
                if all(d[a][b] >= 8 for a, b in itertools.combinations(s, 2)):
                    h = g + (mask,); new.setdefault(canon(h, n), h)
        cur = new
    return list(cur.values())

def small(mx):
    ex, G, bad = {}, {}, 0
    for m in range(1, 7):
        for n in range(1, 7):
            if m + n > mx: continue
            G[m, n] = all_graphs(m, n); ex[m, n] = max(sum(bin(r).count("1") for r in g) for g in G[m, n])
    print("ex by exhaustion", {k: v for k, v in ex.items() if k[0] <= k[1]}, "classes", sum(map(len, G.values())), flush=True)
    U = lambda a, b: ex[a, b]
    stat = collections.Counter()
    for (m, n), L in G.items():
        if m < 2 or n < 2: continue
        for g in L:                 # every graph, true bounds ex, own labelling
            E = sum(bin(r).count("1") for r in g)
            if E == 0: continue
            R = [{j for j in range(n) if r >> j & 1} for r in g]; C = [{a for a in range(m) if j in R[a]} for j in range(n)]
            for V, nm in ((U, "ex"), (UG(R, C), "UG"), (lambda a, b: a * b, "ab")):
                pr = dict(collections.Counter(map(len, C)))
                for p in ([None, pr] if E > m else [None]):
                    try: M = enc2.build(m, n, E, V, profile=p)
                    except (IndexError, ValueError, AssertionError) as e:
                        stat["crash E<=n:%s" % (E <= n)] += 1; continue
                    ok = not M.trivial and solve(M, label(R, C, M.root)); stat["graph ok" if ok else "graph BAD"] += 1
                    if not ok: bad += 1; print("FAIL", nm, m, n, E, p, R)
        if m + n > 4:               # ex / ex+1 decided by the CNFs
            for E, want in ((ex[m, n], True), (ex[m, n] + 1, False)):
                M = enc2.build(m, n, E, U); r = solve(M); stat["cell ok" if r == want else "cell BAD"] += 1; bad += r != want
                if E > m and not M.trivial:
                    ps = enc2.profiles(m, n, E, max(0, E - U(min(m, n-1), max(m, n-1))) if n > 1 else 0)
                    r = any(solve(enc2.build(m, n, E, U, profile=p)) for p in ps); stat["cell-prof ok" if r == want else "cell-prof BAD"] += 1; bad += r != want
    # completeness of the symmetry breaking: iso classes of all models, weak bounds
    for (m, n), L in G.items():
        if not (3 <= m <= 5 and 3 <= n <= 5): continue
        by = collections.defaultdict(set)
        for g in L: by[sum(bin(r).count("1") for r in g)].add(canon(g, n))
        for E in by:
            if E <= n and E > m or E == 0: continue
            M = enc2.build(m, n, E, lambda a, b: a * b); S = Cadical153(bootstrap_with=M.enc.clauses); seen = set(); k = 0
            while S.solve():
                mo = set(v for v in S.get_model() if 0 < v <= m * n); k += 1
                seen.add(canon(tuple(sum(1 << j for j in range(n) if M.x[a][j] in mo) for a in range(m)), n))
                S.add_clause([-v if v in mo else v for v in range(1, m * n + 1)])
            S.delete(); good = seen == by[E]; stat["classes ok" if good else "classes BAD"] += 1; bad += not good
            stat["models"] += k; stat["classes"] += len(by[E])
    print("small", dict(stat), "bad", bad)

if __name__ == "__main__":
    a = list(map(int, sys.argv[2:]))
    rand(*a) if sys.argv[1] == "rand" else small(*a)
