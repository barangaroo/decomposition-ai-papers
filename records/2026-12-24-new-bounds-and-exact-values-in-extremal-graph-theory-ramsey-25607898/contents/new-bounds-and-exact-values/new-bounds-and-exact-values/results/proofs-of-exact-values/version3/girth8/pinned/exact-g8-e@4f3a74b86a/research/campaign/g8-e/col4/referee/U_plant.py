#!/usr/bin/env python3
"""Referee U: planted-graph tests of encU.build and of the case lists.
usage: U_plant.py SEED COUNT MODE      MODE = mark | nomark | free (small graphs, no units, full solve)
For every planted H (girth >= 8, lines of size 3 and 4, marked pair valid by D1):
  * the CNF with the joins fixed (lex-max numbering under the kept generators) and the TRUE marks forced must be SAT,
    for a chosen root (preferring roots through a marked point of H-degree 2, through a marked point, through a point on 3 size-4 lines)
  * with marks free as well: SAT
  * mutations (one edge more; top5 one fewer with forced marks; one meeting off the root removed): UNSAT expected
  * list test: if y == 8 (mark) or y == 6 (nomark) and M <= 26, the case must be in confU's list up to isomorphism (keys from U_cases)"""
import itertools, os, random, subprocess, sys, types, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..')
from collections import Counter
import enc4, encU, U_gen
CAD = '/home/user/decomposition.ai/research/f42-work/bin/cadical'; TMP = '/tmp/claude-0/s/346483691501/scratchpad/refU'
def girth8(M, L):
    """own check: bipartite incidence graph has no cycle of length < 8 (BFS from every vertex)"""
    adj = {}
    for j, l in enumerate(L):
        for i in l: adj.setdefault(('p', i), []).append(('l', j)); adj.setdefault(('l', j), []).append(('p', i))
    for s in adj:
        dist = {s: 0}; par = {s: None}; q = [s]
        for a in q:
            for b in adj[a]:
                if b == par[a]: continue
                if b in dist:
                    if dist[a] + dist[b] + 1 < 8: return False
                else: dist[b] = dist[a] + 1; par[b] = a; q.append(b)
    return True
def joinsets(M, L):
    J = [set() for _ in range(M)]
    for l in L:
        for a in l: J[a] |= set(l) - {a}
    return J
def grow(N, rnd, y4, p3extra=1.0):
    """size-4 lines first (y4 attempts budget), then size-3 lines, keeping girth 8 and degrees <= 5; prune degree < 3"""
    L = []; J = [set() for _ in range(N)]; deg = [0] * N
    def ok(l): return all(deg[a] < 5 for a in l) and not any(b in J[a] or J[a] & J[b] for a, b in itertools.combinations(l, 2))
    for _ in range(4000):
        if sum(len(l) == 4 for l in L) >= y4: break
        l = rnd.sample(range(N), 4)
        if ok(l):
            L.append(l)
            for a in l: J[a] |= set(l) - {a}; deg[a] += 1
    for _ in range(8000):
        l = rnd.sample(range(N), 3)
        if ok(l):
            L.append(l)
            for a in l: J[a] |= set(l) - {a}; deg[a] += 1
    while L:
        d = Counter(v for l in L for v in l); bad = {v for v in range(N) if d[v] < 3}
        if not bad & {v for l in L for v in l}: break
        L = [l for l in L if not bad & set(l)]
    pts = sorted({v for l in L for v in l}); ix = {v: i for i, v in enumerate(pts)}; return len(pts), [[ix[v] for v in l] for l in L]
def far(M, L):
    J = joinsets(M, L); return [(a, b) for a, b in itertools.combinations(range(M), 2) if b not in J[a] and not J[a] & J[b]]
def marked(M, L, rnd, want2):
    """returns (L', u, v) with D1 valid: degree-2 points subset of {u,v}, u,v H-degree <= 4"""
    if want2:
        cand = [l for l in L if len(l) == 3]; rnd.shuffle(cand)
        for l in cand[:30]:
            K = [x for x in L if x is not l]; d = Counter(v for x in K for v in x)
            if any(d[v] < 2 for v in range(M)): continue
            low = [v for v in range(M) if d[v] == 2]
            if not low or len(low) > 2: continue
            F = [q for q in far(M, K) if set(low) <= set(q) and all(d[v] <= 4 for v in q)]
            if F:
                F4 = [q for q in F if any(d[v] == 4 for v in q)]
                return K, rnd.choice(F4 if F4 and rnd.random() < 0.6 else F)
        return None
    d = Counter(v for x in L for v in x); low = [v for v in range(M) if d[v] == 2]; F = [q for q in far(M, L) if all(d[v] <= 4 for v in q) and set(low) <= set(q)]
    F4 = [q for q in F if any(d[v] == 4 for v in q)]
    return (L, rnd.choice(F4 if F4 and rnd.random() < 0.7 else F)) if F else None
def pattern(M, F):
    pat = {v: tuple(i for i, l in enumerate(F) if v in l) for v in range(M)}; return pat, tuple(sorted(s for s in pat.values() if len(s) > 1))
def numbering(M, L, F, S, r, rd, deg, pat, hi, lo):
    ty, ball, out, lab = encU.place(S, len(F), r, rd)
    oth = lambda v: tuple(i for i in pat[v] if i != r)
    rootp = sorted(F[r], key=lambda v: (-deg[v], -len(oth(v)), oth(v))); assert ty == tuple((deg[v], len(oth(v))) for v in rootp), (ty, rootp)
    o = list(rootp); seq = []
    for v in rootp:
        for i in oth(v): o += [w for w in F[i] if w != v]; seq.append(i)
        for l in L:
            if v in l and len(l) == 3: o += [w for w in l if w != v]
    assert seq == ball and len(set(o)) == len(o); o += [v for v in range(M) if v not in o]; pos = {v: i for i, v in enumerate(o)}
    cur = [pos[v] for v in range(M)]; N = [[pos[v] for v in l] for l in L]; B = enc4.Ball(M, ty); big = [(g, l) for g, l in B.lines if len(l) == 3]
    G = [p for p in B.generators() if all(p[g] == g and {p[v] for v in l} == set(l) for g, l in big)]; rest = B.second + B.outer; prs = list(itertools.combinations(range(M), 2))
    def key(N):
        d = Counter(v for l in N for v in l); J = {x for l in N for x in itertools.combinations(sorted(l), 2)}; return [d[v] >= k for k in range(hi, lo, -1) for v in rest] + [x in J for x in prs]
    best = key(N); ch = True
    while ch:
        ch = False
        for p in G:
            Z = [[p[v] for v in l] for l in N]; k = key(Z)
            if k > best: best, N, ch = k, Z, True; cur = [p[x] for x in cur]
    return {x for l in N for x in itertools.combinations(sorted(l), 2)}, N, lab, cur
REC = {}
_build = enc4.build
def wbuild(R, y, ty, sb=True, units=None, lab=None, hook=None, keep=None, counts=True):
    M = len(R)
    def hook2(rest, NL, X, S_, P, ge, cl, new, card):
        rec = []
        def card2(kind, lits, b):
            if kind == 'equals' and b == 1 and len(lits) == M: rec.append(list(lits))
            return card(kind, lits, b)
        hook(rest, NL, X, S_, P, ge, cl, new, card2)
        if REC.get('force'):
            u, v = REC['force']; assert len(rec) == 2; cl.append([rec[0][u]]); cl.append([rec[1][v]])
    return _build(R, y, ty, sb, units, lab, hook2, keep, counts)
encU.enc4 = types.SimpleNamespace(Ball=enc4.Ball, build=wbuild)
def sat(*a, force=None, **k):
    REC['force'] = force; f = TMP + '/pl_%d.cnf' % os.getpid(); enc4.write(f, *encU.build(*a, **k)); REC['force'] = None
    q = subprocess.run([CAD, '-q', '-t', '200', f], capture_output=True).returncode; os.remove(f); assert q in (10, 20), q; return q == 10
if __name__ == '__main__':
    seed, want, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; rnd = random.Random(seed); st = Counter(); mark = mode not in ('nomark', 'listnomark'); LO = mode.startswith('list')
    keys = None
    kf = TMP + ('/keys_8_26_1.pkl' if mark else '/keys_6_26_0.pkl')
    if os.path.exists(kf) and mode != 'free':
        keys = pickle.load(open(kf, 'rb')); import U_canon; U_canon.setup(8 if mark else 6)
    while st['graphs'] < want:
        if mode == 'free': M, L = U_gen.fromgq(rnd, rnd.choice([22, 23, 24]), rnd.choice([3, 4, 5, 6, 7, 8]))
        elif mode in ('listmark', 'listnomark'): M, L = U_gen.fromgq(rnd, rnd.choice([21, 22, 23, 24, 25, 26]), 8 if mark else 6)
        elif rnd.random() < 0.5: M, L = U_gen.fromgq(rnd, rnd.choice([23, 24, 25, 26, 26, 26]), 8 if mark else 6)
        else: M, L = U_gen.fromgq(rnd, rnd.choice([27, 28, 29, 30, 31]), rnd.choice([5, 6, 7, 8, 9, 10]))
        if L:
            d0 = Counter(v for l in L for v in l)
            if any(d0[v] < 2 for v in range(M)) or (not mark and any(d0[v] < 3 for v in range(M))): continue
        if not L: continue
        uv = ()
        if mark:
            m = marked(M, L, rnd, rnd.random() < 0.7)
            if not m: continue
            L, uv = m
        F = [l for l in L if len(l) == 4]; y = len(F)
        if y < 2: continue
        listable = mode != 'free' and y == (8 if mark else 6) and M <= 26
        assert girth8(M, L); deg = Counter(v for l in L for v in l); Gd = {v: deg[v] + (v in uv) for v in range(M)}; hi = 5; lo = 2 if mark else 3
        assert all(3 <= Gd[v] <= 5 for v in range(M)) and all(deg[v] >= lo for v in range(M))
        pat, S = pattern(M, F)
        # choose root: prefer a line through a marked degree-2 point, else through a marked point, else through a point on 3 lines
        pref = [i for i in range(y) if any(deg[v] == 2 for v in F[i])]; pref2 = [i for i in range(y) if set(uv) & set(F[i])]; pref3 = [i for i in range(y) if any(len(pat[v]) >= 3 for v in F[i])]
        r = rnd.choice(pref or pref2 or pref3 or list(range(y))) if rnd.random() < 0.8 else rnd.randrange(y)
        at = [v for s in S if r in s for v in F[r] if pat[v] == s]; rd = tuple(deg[v] for v in at) + tuple(sorted(deg[v] for v in F[r] if v not in at))
        if LO and not (y == (8 if mark else 6) and M <= 26): continue
        if LO: lab = encU.place(S, y, r, rd)[3]
        else: U, N2, lab, cur = numbering(M, L, F, S, r, rd, deg, pat, hi, lo)
        # the marks in the final numbering: find u,v in N2 by matching lines (positions of points changed by the climb); recompute far pairs with the right degrees instead
        E = sum(deg.values()); c = (S, r, rd)
        st['graphs'] += 1; T = {}
        if LO: pass
        elif mark:
            dN = Counter(v for l in N2 for v in l)
            # candidate images of (u,v): pairs in the new numbering that are far, contain all degree-2 points and have the same H-degrees as u,v
            q = tuple(sorted(cur[x] for x in uv)); assert q in far(M, N2) and all(x in q for x in range(M) if dN[x] == 2) and all(dN[x] <= 4 for x in q); top = sum(dN[x] + (x in q) == hi for x in range(M))
            T['forced true'] = sat(M, y, E, top, c, U, mark=True, force=q)
            if top: T['forced top-1'] = not sat(M, y, E, top - 1, c, U, mark=True, force=q)
            T['free true'] = sat(M, y, E, top, c, U, mark=True)
            T['edge+1'] = not sat(M, y, E + 1, M, c, U, mark=True)
            st['marked deg2'] += any(deg[x] == 2 for x in uv); st['marked deg2 on root'] += any(deg[x] == 2 for x in F[r]); st['marked on root'] += bool(set(uv) & set(F[r]))
            st['marked deg4 (G-deg 5)'] += any(deg[x] == 4 for x in uv); st['marked deg4 & top tight'] += any(deg[x] == 4 for x in uv) and top > 0
            st['marked deg4 on root'] += any(deg[x] == 4 for x in set(uv) & set(F[r]))
        else:
            top = sum(deg[x] == hi for x in range(M)); T['true'] = sat(M, y, E, top, c, U, mark=False)
            if top: T['top-1'] = not sat(M, y, E, top - 1, c, U, mark=False)
            T['edge+1'] = not sat(M, y, E + 1, M, c, U, mark=False)
        z = [i for i, s in enumerate(S) if r not in s]
        if z and not LO: i = rnd.choice(z); T['meet removed'] = not sat(M, y, E, M, (S[:i] + S[i + 1:], r, rd), U, mark=mark)
        if mode == 'free':
            top = sum(Gd[x] == hi for x in range(M)); T['no units'] = sat(M, y, E, top, c, None, mark=mark)
        st['three on a point'] += any(len(s) > 2 for s in S); st['twins'] += len(set(lab)) < len(lab); st['meet off root'] += bool(z)
        if keys is not None and listable:
            ok = False; anyr = False
            for rr in range(y):
                atr = [s for s in S if rr in s]; k = len(atr); sc = sum(len(s) - 1 for s in atr) + sum(2 * (deg[v] - 3) for v in F[rr])
                if not mark and sc < 5: continue
                anyr = True; P = tuple(sorted(sum(1 << l for l in s) for s in S))
                lab_ = [(sum(1 << l for l in s), deg[v]) for s in atr for v in F[rr] if pat[v] == s]; oth = [deg[v] for v in F[rr] if len(pat[v]) < 2]
                kk = U_canon.ckey(P, rr, lab_, oth)
                if kk in keys: ok = True
                elif not mark: st['BAD list root (score>=5 not listed)'] += 1; st['BAD'] += 1; print('BAD listroot', M, S, rr, lab_, oth, flush=True)
            if anyr: T['in list'] = ok; st['list tested'] += 1
        for q in T:
            if not T[q]: st['BAD ' + q] += 1; st['BAD'] += 1; print('BAD', q, M, y, S, r, rd, uv, L, flush=True)
        if st['graphs'] % 25 == 0: print(dict(st), flush=True)
    print(sys.argv[1:], dict(st), 'bad', st['BAD'], flush=True)
