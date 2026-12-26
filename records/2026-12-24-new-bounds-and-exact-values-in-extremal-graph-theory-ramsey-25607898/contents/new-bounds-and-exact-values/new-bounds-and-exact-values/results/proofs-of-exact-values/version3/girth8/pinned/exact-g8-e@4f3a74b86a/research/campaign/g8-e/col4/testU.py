#!/usr/bin/env python3
"""testU.py SEED COUNT grow|gq MARK : false-UNSAT tests of encU.build.  A girth-8 graph H with column sizes 3, 4 is built (testC.py); with MARK = 1 two points u, v that are not joined and have no common
joined point are chosen, if possible after removing a line so that one of them has degree 2.  Its pattern is read off, any size-4 line is the root, the joins are fixed as units: SAT expected.
UNSAT expected after one change: one edge more; one row of degree hi fewer allowed (if that is tight); one meeting removed.  Also: the case must be in the list confU.cases when M, y are small (root = the one confU picks)."""
import itertools, os, random, subprocess, sys, encU, confU, enc4, test4, testC, decode
from collections import Counter
def renum(M, L, c, hi, lo):
    """joins in the lex-largest numbering that fits encU.place"""
    S, r, rd, F, at = c; oth = lambda v: tuple(i for i, l in enumerate(F) if v in l and i != r); deg = Counter(v for l in L for v in l); rootp = sorted(F[r], key=lambda v: (-deg[v], -len(oth(v)), oth(v))); ty, ball, out, lab = encU.place(S, len(F), r, rd)
    assert ty == tuple((deg[v], len(oth(v))) for v in rootp); o = list(rootp)
    for v in rootp:
        for l in [F[i] for i in oth(v)] + [l for l in L if v in l and len(l) == 3]: o += [w for w in l if w != v]
    assert len(set(o)) == len(o) and [i for v in rootp for i in oth(v)] == ball; o += [v for v in range(M) if v not in o]; pos = {v: i for i, v in enumerate(o)}; N = [[pos[v] for v in l] for l in L]; B = enc4.Ball(M, ty)
    big = [(g, l) for g, l in B.lines if len(l) == 3]; G = [p for p in B.generators() if all(p[g] == g and {p[v] for v in l} == set(l) for g, l in big)]; prs = list(itertools.combinations(range(M), 2)); rest = B.second + B.outer
    def key(L):
        d = Counter(v for l in L for v in l); J = {x for l in L for x in itertools.combinations(sorted(l), 2)}; return [d[v] >= k for k in range(hi, lo, -1) for v in rest] + [x in J for x in prs]
    best = key(N); ch = True
    while ch:
        ch = False
        for p in G:
            Z = [[p[v] for v in l] for l in N]; k = key(Z)
            if k > best: best, N, ch = k, Z, True
    return {x for l in N for x in itertools.combinations(sorted(l), 2)}
def far(M, L):
    J = {v: set() for v in range(M)}
    for l in L:
        for a in l: J[a] |= set(l) - {a}
    return [(a, b) for a, b in itertools.combinations(range(M), 2) if b not in J[a] and not J[a] & J[b]]
def pick(M, L, rnd):
    """(L', u, v): marked pair, possibly after removal of one size-3 line through u"""
    deg = Counter(v for l in L for v in l); T = [l for l in L if len(l) == 3 and sorted(deg[v] for v in l)[1] >= 4]; rnd.shuffle(T)
    for l in T[:5]:
        K = [x for x in L if x is not l]; d = Counter(v for x in K for v in x); low = [v for v in range(M) if d[v] == 2]
        F = [q for q in far(M, K) if set(low) <= set(q)]
        if low and F: return K, rnd.choice(F)
    F = far(M, L); return (L, rnd.choice(F)) if F else (None, None)
def sat(*a, **k):
    try: cnf = encU.build(*a, **k)
    except ValueError as e:                                                    # more edges than the degrees allow: the count has no solution
        assert 'Wrong bound' in str(e); return False
    f = test4.S + '/tU_%d.cnf' % os.getpid(); enc4.write(f, *cnf); q = subprocess.run([test4.CAD, '-q', '-t', '300', f], capture_output=True).returncode; os.remove(f); assert q in (10, 20), q; return q == 10
if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[1])); want = int(sys.argv[2]); mark = sys.argv[4] == '1'; st = Counter()
    while st['graphs'] < want:
        M, L = testC.gq(rnd) if sys.argv[3] == 'gq' else test4.grow(rnd.choice([20, 22, 24, 26, 28, 32, 36]), rnd, rnd.choice([.1, .3, .5, .8])); uv = ()
        if not L: continue
        if mark:
            L, uv = pick(M, L, rnd)
            if not L: continue
        F = [l for l in L if len(l) == 4]; y = len(F)
        if not 2 <= y <= 12: continue
        assert decode.girth8(M, L); deg = Counter(v for l in L for v in l); Gd = {v: deg[v] + (v in uv) for v in range(M)}; hi = max(4, max(Gd.values())); lo = 2 if mark else 3; assert min(Gd.values()) >= 3; r = rnd.randrange(y)
        pat = {v: tuple(i for i, l in enumerate(F) if v in l) for v in range(M)}; S = tuple(sorted(s for s in pat.values() if len(s) > 1)); at = [v for s in S if r in s for v in F[r] if pat[v] == s]; rd = tuple(deg[v] for v in at) + tuple(sorted(deg[v] for v in F[r] if v not in at))
        U = renum(M, L, (S, r, rd, F, at), hi, lo); E = sum(deg.values()); top = sum(d == hi for d in Gd.values()); a = lambda E, top, S: sat(M, y, E, top, (S, r, rd), U, mark=mark, hi=hi)
        T = {'true': a(E, top, S), 'edge': not a(E + 1, M, S)}; st['graphs'] += 1
        if mark: top = min(sum(deg[v] + (v in q) == hi for v in range(M)) for q in far(M, L) if all(deg[v] < hi for v in q) and all(v in q for v in range(M) if deg[v] == 2)); T['true, fewest'] = a(E, top, S)     # other marked pairs may need fewer points of degree hi
        if top: T['top'] = not a(E, top - 1, S); st['top tight'] += 1
        z = [i for i, s in enumerate(S) if r not in s]; st['degree 2'] += min(deg.values()) == 2; st['degree 2 on root'] += 2 in rd; st['marked on root'] += bool(set(uv) & set(F[r])); st['three on a point'] += any(len(s) > 2 for s in S); lab = encU.place(S, y, r, rd)[3]; st['twins'] += len(set(lab)) < len(lab)
        if z: i = rnd.choice(z); T['meet'] = not a(E, top, S[:i] + S[i + 1:]); st['meeting removed'] += 1
        if y <= 6 and hi <= 5:                                                  # the list contains the case, up to renaming
            C = confU.cases(M, y, mark=mark) if M >= 24 else confU.cases(max(M, 20 + 6), y, mark=mark); st['in the list'] += 1; q = min(itertools.permutations(range(y)), key=lambda q: confU.img(S, q)) if S else None; can = [c for c in C if len(c[0]) == len(S)]; hit = False
            for c in can:
                for p in itertools.permutations(range(y)):
                    if confU.img(S, p) != c[0]: continue
                    rr = p.index(c[1]); f = Counter((tuple(sorted(p[l] for l in pat[v])), deg[v]) for v in F[rr]); k = [s for s in c[0] if c[1] in s]; g = Counter([(s, d) for s, d in zip(k, c[2])] + [((c[1],), d) for d in c[2][len(k):]])
                    if f == g: hit = True; break
                if hit: break
            T['list'] = hit
        for q in T:
            if not T[q]: st['BAD ' + q] += 1; st['BAD'] += 1; print('BAD', q, M, y, S, r, rd, hi, uv, L if q == 'true' else '', flush=True)
    print(sys.argv[1:], dict(st), 'bad', st['BAD'], flush=True)
