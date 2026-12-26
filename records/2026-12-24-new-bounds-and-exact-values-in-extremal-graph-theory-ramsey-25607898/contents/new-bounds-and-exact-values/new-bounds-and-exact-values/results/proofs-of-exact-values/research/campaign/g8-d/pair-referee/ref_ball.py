#!/usr/bin/env python3
"""Referee tests of g8-b's ball.py and the `ball` argument of encode_loc.py.   ref_ball.py G8B_DIR types|planted SEED|small M N|mutants
types   : own enumeration of degree-labelled depth-2/3 trees (counting, via multiset recursion) vs types(); no duplicate up to isomorphism.
planted : generated girth-8 graphs, EVERY class of root, random root vertex, depth 2 and 3: the real ball must be on the list, and the graph, relabelled to
          match units() and then sorted outside the ball, must satisfy the CNF of exactly that index with x fixed; spoiled copies must fail.
small   : every (D,R): realised by a girth-8 matrix <=> some index of a root is SAT, for every root class and both depths.
mutants : wrong edits of ball.py / encode_loc.py must be caught by planted or small."""
import itertools as it, os, random, sys, types as TY
from collections import Counter
G = os.path.abspath(sys.argv[1]); sys.path.insert(0, G)
import ref_encoder as E
SB, SL = open(G + "/ball.py").read(), open(G + "/encode_loc.py").read()
def mods(b=SB, l=SL):
    L = TY.ModuleType("L"); exec(compile(l, "L", "exec"), L.__dict__); B = TY.ModuleType("B"); exec(compile(b, "B", "exec"), B.__dict__); return B, L
def canon(t): return (t[0], tuple(sorted((canon(c) for c in t[1]), reverse=True)))
def my_types(D, R, side, deg, L):
    """own: grow level by level; a state is the multiset of open vertices' subtrees, built bottom-up by explicit products"""
    C = {"r": Counter(R), "c": Counter(D)}; o = {"r": "c", "c": "r"}; out = set()
    def grow(s, d, depth, avail, root):       # yields (canonical tree, remaining availability)
        if avail.get((s, d), 0) == 0: return
        a = dict(avail); a[s, d] -= 1
        if depth == 0: yield (d, ()), a; return
        def kids(k, last, a):
            if k == 0: yield (), a; return
            seen = set()
            for e in sorted((e for e in C[o[s]] if e > 0), reverse=True):
                for t, a2 in grow(o[s], e, depth - 1, a, False):
                    if last is not None and t > last: continue
                    if t in seen: continue
                    seen.add(t)
                    for r, a3 in kids(k - 1, t, a2): yield (t,) + r, a3
        for ch, a2 in kids(d if root else d - 1, None, a): yield (d, ch), a2
    av = {(s, d): k for s in C for d, k in C[s].items()}
    for t, _ in grow(side, deg, L, av, True): out.add(canon(t))
    return out
def ball_tree(adj, dg, v, L, par=None): return (dg[v], tuple(ball_tree(adj, dg, w, L - 1, v) for w in adj[v] if w != par) if L else ())
def match(adj, dg, v, t, L, par=None):
    """order the real ball like the listed tree t: nested (vertex, children)"""
    if L == 0: return v, []
    left = [w for w in adj[v] if w != par]; ch = []
    for c in t[1]:
        for w in left:
            if canon(ball_tree(adj, dg, w, L - 1, v)) == canon(c): ch.append(match(adj, dg, w, c, L - 1, v)); left.remove(w); break
        else: raise AssertionError("no match")
    assert not left; return v, ch
def one(B, Lm, M, n, side, deg, L, rnd, cap=3000):
    """returns None if skipped, else (index found, CNF satisfied)"""
    m = len(M); adj = {("r", i): [("c", j) for j in range(n) if M[i] >> j & 1] for i in range(m)}; adj.update({("c", j): [("r", i) for i in range(m) if M[i] >> j & 1] for j in range(n)})
    for v in adj: rnd.shuffle(adj[v])
    dg = {v: len(adj[v]) for v in adj}; R = sorted((dg["r", i] for i in range(m)), reverse=True); D = sorted((dg["c", j] for j in range(n)), reverse=True); root = rnd.choice([v for v in adj if v[0] == side and dg[v] == deg])
    try: T = B.types(D, R, "%s%dd%d" % (side, deg, L), cap)[0]
    except B.TooMany: return None
    k = [i for i, t in enumerate(T) if canon(t) == canon(ball_tree(adj, dg, root, L))]
    if len(k) != 1: return False, False
    t = T[k[0]]; mt = match(adj, dg, root, t, L); order = {"r": [], "c": []}; lev = [mt]     # breadth-first, the traversal order of units()
    while lev: [order[v[0]].append(v) for v, _ in lev]; lev = [c for _, ch in lev for c in ch]
    pos = {}
    for s, A in (("r", R), ("c", D)):
        nx = {d: A.index(d) for d in set(A)}; inb = set(order[s]); assert len(inb) == len(order[s])
        rest = [v for v in adj if v[0] == s and v not in inb]; rnd.shuffle(rest)
        for v in order[s] + rest: pos[v] = nx[dg[v]]; nx[dg[v]] += 1
    X = [[0] * n for _ in range(m)]
    for v in adj:
        if v[0] == "r":
            for w in adj[v]: X[pos[v]][pos[w]] = 1
    fr = [pos[v] for v in adj if v[0] == "r" and v not in set(order["r"])]; fc = [pos[v] for v in adj if v[0] == "c" and v not in set(order["c"])]
    while True:                                                       # sort outside the ball, inside degree classes, to a fixpoint
        Y = [r[:] for r in X]
        for d in set(R):
            I = sorted(i for i in fr if R[i] == d); Z = sorted((Y[i][:] for i in I), reverse=True)
            for i, z in zip(I, Z): Y[i] = z
        for d in set(D):
            J = sorted(j for j in fc if D[j] == d); Z = sorted(([Y[i][j] for i in range(m)] for j in J), reverse=True)
            for j, z in zip(J, Z):
                for i in range(m): Y[i][j] = z[i]
        if Y == X: break
        X = Y
    fx = [(1 if X[i][j] else -1) * (i * n + j + 1) for i in range(m) for j in range(n)]
    U = B.units(m, n, D, R, t, side, L); return True, E.sat(Lm, m, n, D, 0, R, True, U, fix=fx)
def planted(B, Lm, seed, full=True, verbose=True):
    rnd = random.Random(seed); k = bad = sk = 0
    for nm, M0, n0 in E.graphs(rnd, full):
        for M, n in ((M0, n0), (E.transpose(M0, n0), len(M0))):
            r, c = E.degs(M, n)
            for side, A in (("r", r), ("c", c)):
                for d in sorted(set(A) - {0}):
                    for L in (2, 3):
                        q = one(B, Lm, M, n, side, d, L, rnd, 3000 if full else 400)
                        if q is None: sk += 1; continue
                        k += 1; bad += q != (True, True)
                        if bad and not verbose: return bad
    if verbose: print("planted seed %d: %d checks, failures %d, skipped (too many types) %d" % (seed, k, bad, sk), flush=True)
    return bad
def small(B, Lm, m, n, verbose=True):
    S = set(); k = bad = 0
    for M in it.combinations_with_replacement(range(1 << n), m):
        if E.good(M): r, c = E.degs(M, n); S.add((tuple(sorted(c, reverse=True)), tuple(sorted(r, reverse=True))))
    for D in it.combinations_with_replacement(range(m, 0, -1), n):
        for R in it.combinations_with_replacement(range(n, 0, -1), m):
            if sum(R) != sum(D): continue
            for side, A in (("r", R), ("c", D)):
                for d in set(A):
                    for L in (2, 3):
                        T = B.types(list(D), list(R), "%s%dd%d" % (side, d, L))[0]; got = any(E.sat(Lm, m, n, list(D), 0, list(R), True, B.units(m, n, list(D), list(R), t, side, L)) for t in T); k += 1; bad += got != ((D, R) in S)
        if bad and not verbose: return bad
    if verbose: print("small %dx%d: %d (pair, root) cases, mismatches %d" % (m, n, k, bad), flush=True)
    return bad
MB = [("fits off by one", "all(v <= cls[s][d]", "all(v < cls[s][d]"), ("children strictly increasing", "rec(z, left - 1", "rec(z + 1, left - 1"), ("child count d", "need = d if isroot else d - 1", "need = d if isroot else max(d - 2, 0)"),
      ("last type dropped", "return [t for t, _ in sub(side, deg, L, True)]", "return [t for t, _ in sub(side, deg, L, True)][:-1]"), ("wrong side of matrix", "i, j = (v, w) if s == 'r' else (w, v)", "i, j = (v, w)"),
      ("leaf lines fixed too", "for depth in range(L):", "for depth in range(L + 1):"), ("used rows not reported", "used['r'], used['c']", "set(), used['c']"), ("degree-1 vertices skipped", "if e > 0 for x", "if e > 1 for x")]
ML = [("lex over ball rows", "fr = [i for i in range(m) if i not in ur]", "fr = list(range(m))"), ("lex over ball columns", "fc = [j for j in range(n) if j not in uc]", "fc = list(range(n))"), ("lex across classes", "if R[i] == R[k]: lex", "if True: lex")]
if __name__ == "__main__":
    B, Lm = mods(); mode = sys.argv[2]
    if mode == "types":
        n = bad = tot = 0; from encode_type import parse
        L = [("4x4,3x9,2x5", "4x2,3x15"), ("3x4,2x3", "4x2,3x2,2x2"), ("3x2,2x4,1x2", "4x1,3x2,2x3"), ("4x3,3x6", "3x10"), ("5x1,4x2,3x3,2x2", "4x4,3x2,2x2,1x2")]
        for D, R in [(parse(a), parse(b)) for a, b in L]:
            for s, A in (("r", R), ("c", D)):
                for d in sorted(set(A)):
                    for dep in (2, 3):
                        try: T = B.types(D, R, "%s%dd%d" % (s, d, dep), 20000)[0]
                        except B.TooMany: continue
                        c = {canon(t) for t in T}; ok = c == my_types(D, R, s, d, dep) and len(c) == len(T); n += 1; bad += not ok; tot += len(T)
        print("types: %d lists (%d trees), %d differ" % (n, tot, bad)); sys.exit(bad)
    if mode == "planted": sys.exit(planted(B, Lm, int(sys.argv[3])))
    if mode == "small": sys.exit(small(B, Lm, int(sys.argv[3]), int(sys.argv[4])))
    miss = 0
    for nm, a, b, w in [(*x, "b") for x in MB] + [(*x, "l") for x in ML]:
        src = SB if w == "b" else SL; assert src.count(a) == 1, nm; m = mods(SB.replace(a, b), SL) if w == "b" else mods(SB, SL.replace(a, b))
        try: r = "planted" if planted(*m, 5, False, False) else "small" if small(*m, 3, 3, False) else None
        except Exception as x: r = "crash (%s)" % type(x).__name__
        miss += r is None; print("mutant %-30s %s" % (nm, "caught by " + r if r else "MISSED"), flush=True)
    sys.exit(miss)
