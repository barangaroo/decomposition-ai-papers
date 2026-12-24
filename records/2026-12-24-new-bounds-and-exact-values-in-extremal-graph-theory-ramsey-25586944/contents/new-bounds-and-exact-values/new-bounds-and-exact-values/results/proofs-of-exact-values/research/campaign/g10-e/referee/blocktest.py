"""Round 2: tests of enc2.build(blocks=True) (SOUNDNESS section 6).  Own labelling: reftest.label with ties among equal columns of the
root broken by largest degree in B_j.
 rand SEED SECS   random / tree-like / witness-free graphs, tight graph-specific U, x fixed -> SAT;  wrong tie order -> must be UNSAT
 small MAXSUM     all classes: fixed labelling SAT; ex / ex+1 by brute force; classes of all models = all classes"""
import collections, random, sys, time
sys.dont_write_bytecode = True
import reftest as T
from reftest import enc2, solve, canon, Cadical153

def label2(R, C, root, wrong=False):
    m, n = len(R), len(C)
    w = [sum(len(C[j]) - 1 for j in R[a]) for a in range(m)]
    if root == "w": r = max((a for a in range(m) if len(R[a]) >= 2), key=lambda a: (w[a], len(R[a])))
    else: r = max(range(m), key=lambda a: len(R[a]))
    big = {j: max([len(R[a]) for a in C[j] if a != r], default=0) for j in R[r]}
    cols = sorted(R[r], key=lambda j: (-len(C[j]), big[j] if wrong else -big[j]))
    mixed = any(len(C[a]) == len(C[b]) and big[a] != big[b] for a, b in zip(cols, cols[1:]))
    rows = [r]
    for j in cols: rows += sorted(C[j] - {r}, key=lambda a: -len(R[a]))
    P = [c for a in rows[1:] for c in R[a] if c not in cols]
    rc = P + [j for j in range(n) if j not in cols and j not in P]; rr = [a for a in range(m) if a not in rows]
    while True:
        rr2 = sorted(rr, key=lambda a: [j in R[a] for j in cols + rc], reverse=True)
        rc2 = sorted(rc, key=lambda j: [a in C[j] for a in rows + rr2], reverse=True)
        if (rr2, rc2) == (rr, rc): break
        rr, rc = rr2, rc2
    X = [[int(j in R[a]) for j in cols + rc] for a in rows + rr]
    return X, mixed, any(len(C[j]) == 1 for j in cols)

def tree(rng):
    """root row with k columns, equal sizes in runs, grandchildren of varied degree, then random girth-safe edges"""
    R = [set()]; nc = 0; k = rng.randint(3, 5); s = rng.randint(1, 3)
    for i in range(k):
        R[0].add(nc); j = nc; nc += 1
        for _ in range(max(0, s - (rng.random() < .3))):
            a = {j}
            for _ in range(rng.randint(0, 3)): a.add(nc); nc += 1
            R.append(a)
    for _ in range(rng.randint(0, 3)): R.append(set())
    n = nc + rng.randint(0, 1); C = [{a for a in range(len(R)) if j in R[a]} for j in range(n)]
    for _ in range(rng.randint(0, 200)):
        a, j = rng.randrange(len(R)), rng.randrange(n)
        if j not in R[a] and T.far_enough(R, C, a, j): R[a].add(j); C[j].add(a)
    return R, C

def one(R, C, U, cnt, tag, rng=None):
    m, n = len(R), len(C); E = sum(map(len, R)); bad = 0
    if E == 0: return 0
    prof = dict(sorted(collections.Counter(map(len, C)).items()))
    root = "w" if E > max(m, n) else "deg"
    for p in ([None, prof] if root == "w" else [None]):
        M = enc2.build(m, n, E, U, profile=p, blocks=True, root=root)
        if M.trivial: print("TRIVIAL", R); bad += 1; continue
        X, mixed, one1 = label2(R, C, M.root); ok = solve(M, X)
        cnt["ok" if ok else "BAD"] += 1; cnt["mixed equal cols"] += mixed; cnt["deg1 root col"] += one1; cnt["root " + M.root] += 1
        cnt["profile"] += p is not None; cnt["rlo<2"] += M.rlo < 2; cnt["rlo>=2"] += M.rlo >= 2
        if not ok: bad += 1; print("FAIL", tag, m, n, E, p, R, flush=True)
        if mixed:
            r = solve(M, label2(R, C, M.root, True)[0]); cnt["wrong order rejected" if not r else "wrong order ACCEPTED"] += 1
    return bad

def rand(seed, secs):
    rng = random.Random(seed); t0 = time.time(); cnt = collections.Counter(); bad = 0
    while time.time() - t0 < secs:
        if rng.random() < .6: R, C = tree(rng)
        else: R, C, _ = T.rnd_graph(rng.randint(4, 12), rng.randint(4, 14), rng, rng.choice([999, 999, 14, 18]), rng.choice([0, 1, 2]))
        if len(R) > 17 or len(C) > 20: continue
        for _ in (0, 1):
            U0 = T.UG(R, C); sl = rng.choice([0, 0, 1, 3]); bad += one(R, C, lambda a, b: U0(a, b) + sl, cnt, "rand")
            R, C = C, R
    print("blocks rand", seed, dict(cnt), "bad", bad)

def small(mx):
    G, ex, bad, cnt = {}, {}, 0, collections.Counter()
    for m in range(1, 7):
        for n in range(1, 7):
            if m + n <= mx: G[m, n] = T.all_graphs(m, n); ex[m, n] = max(sum(bin(r).count("1") for r in g) for g in G[m, n])
    U = lambda a, b: ex[a, b]
    for (m, n), L in G.items():
        if min(m, n) < 2 or m + n < 5: continue
        for g in L:
            R = [{j for j in range(n) if r >> j & 1} for r in g]; C = [{a for a in range(m) if j in R[a]} for j in range(n)]
            for V in (U, T.UG(R, C)): bad += one(R, C, V, cnt, "small")
        for E, want in ((ex[m, n], True), (ex[m, n] + 1, False)):
            root = "w" if E > max(m, n) else "deg"
            M = enc2.build(m, n, E, U, root=root, blocks=True); r = solve(M); cnt["cell ok" if r == want else "cell BAD"] += 1; bad += r != want
            if root == "w" and not M.trivial:
                ps = enc2.profiles(m, n, E, max(0, E - U(min(m, n-1), max(m, n-1))))
                r = any(solve(enc2.build(m, n, E, U, profile=p, blocks=True)) for p in ps); cnt["cell-prof ok" if r == want else "cell-prof BAD"] += 1; bad += r != want
        if min(m, n) >= 3 and max(m, n) <= 5:
            by = collections.defaultdict(set)
            for g in L: by[sum(bin(r).count("1") for r in g)].add(canon(g, n))
            for E in by:
                if not E: continue
                M = enc2.build(m, n, E, lambda a, b: a * b, root="w" if E > max(m, n) else "deg", blocks=True); S = Cadical153(bootstrap_with=M.enc.clauses); seen = set()
                while S.solve():
                    mo = set(v for v in S.get_model() if 0 < v <= m * n); cnt["models"] += 1
                    seen.add(canon(tuple(sum(1 << j for j in range(n) if M.x[a][j] in mo) for a in range(m)), n))
                    S.add_clause([-v if v in mo else v for v in range(1, m * n + 1)])
                S.delete(); cnt["classes ok" if seen == by[E] else "classes BAD"] += 1; bad += seen != by[E]
    print("blocks small", mx, dict(cnt), "bad", bad)
if __name__ == "__main__": globals()[sys.argv[1]](*map(int, sys.argv[2:]))
