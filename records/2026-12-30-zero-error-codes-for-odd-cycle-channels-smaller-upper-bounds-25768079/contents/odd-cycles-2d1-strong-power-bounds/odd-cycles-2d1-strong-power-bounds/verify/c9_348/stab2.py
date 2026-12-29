"""C_9^3 stability: case branching (2026-12-24).
Claim(size, cap): no independent A in C_9^3 with |A| >= size and |A cap T| <= cap for all 72 templates T.
WLOG (translations) windows x,y,z in {0,1} have 18 points (size >= 78 forces >= 3 full windows per axis).
Up to the 48 maps (coordinate permutations, reflections u -> 1-u) fixing {0,1}^3 the triple of projections is one of a few orbit
representatives. A second full window exists on each axis at some j in 1..8; all projections are maximum sets of C_9^2.
Necessary tube rule: for an x-window at j with projection E (coords y,z) and a y-window at k with projection F (coords x,z),
multiset{z: (y,z) in E, y in {k,k+1}} == multiset{z: (x,z) in F, x in {j,j+1}}; analogously for other axis pairs."""
import sys, itertools, json, c9lib as L
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from c9sq import S18
S18i = {E: i for i, E in enumerate(S18)}
W = lambda j: (j % 9, (j + 1) % 9)
def tube_ok(a1, j1, E1, a2, j2, E2):
    """window on axis a1 at j1 with projection E1 (coords = other axes in increasing order), same for a2."""
    oth1 = [c for c in range(3) if c != a1]; oth2 = [c for c in range(3) if c != a2]
    free = [c for c in range(3) if c not in (a1, a2)][0]
    m1 = sorted(e[oth1.index(free)] for e in E1 if e[oth1.index(a2)] in W(j2))
    m2 = sorted(e[oth2.index(free)] for e in E2 if e[oth2.index(a1)] in W(j1))
    return m1 == m2
def triple_ok(t):
    return all(tube_ok(a, 0, t[a], b, 0, t[b]) for a, b in ((0, 1), (0, 2), (1, 2)))
triples = [t for t in itertools.product(S18, repeat=3) if triple_ok(t)]
assert len(triples) == 176, len(triples)
def act(g, t):
    perm, fl = g     # new coordinate a takes old coordinate perm[a], reflected if fl[a]
    def mp(p): return tuple(((1 - p[perm[a]]) % 9) if fl[a] else p[perm[a]] for a in range(3))
    new = []
    for d in range(3):
        od = perm[d]; oo = [c for c in range(3) if c != od]; on = [c for c in range(3) if c != d]
        E = set()
        for e in t[od]:
            p = [0, 0, 0]; p[oo[0]], p[oo[1]] = e   # window coordinate value irrelevant (0 or 1 maps into {0,1})
            q = mp(p); E.add((q[on[0]], q[on[1]]))
        new.append(frozenset(E))
    return tuple(new)
G = [(p, f) for p in itertools.permutations(range(3)) for f in itertools.product((0, 1), repeat=3)]
tset = set(triples); seen = set(); reps = []
for t in triples:
    if t in seen: continue
    orb = {act(g, t) for g in G}
    assert orb <= tset
    seen |= orb; reps.append(t)
assert seen == tset
def branches():
    out = []
    for oi, t in enumerate(reps):
        for j in range(1, 9):
            for Ex2 in S18:
                if not (tube_ok(0, j, Ex2, 1, 0, t[1]) and tube_ok(0, j, Ex2, 2, 0, t[2])): continue
                xw = [(0, t[0]), (j, Ex2)]
                for k in range(1, 9):
                    for Ey2 in S18:
                        if not all(tube_ok(0, jj, E, 1, k, Ey2) for jj, E in xw) or not tube_ok(1, k, Ey2, 2, 0, t[2]): continue
                        yw = [(0, t[1]), (k, Ey2)]
                        for l in range(1, 9):
                            for Ez2 in S18:
                                if all(tube_ok(0, jj, E, 2, l, Ez2) for jj, E in xw) and all(tube_ok(1, kk, E, 2, l, Ez2) for kk, E in yw):
                                    out.append((oi, xw, yw, [(0, t[2]), (l, Ez2)]))
    return out
P3 = L.pts(3); idx = {p: i + 1 for i, p in enumerate(P3)}
T72 = L.templates3()
PEDGES = [(p, q) for i, p in enumerate(P3) for q in P3[i + 1:] if L.adj(p, q)]
def build(size, cap, br):
    """Formula for one case. Words excluded by the six full windows are dropped; c.pts[v-1] is the word of variable v."""
    oi, xw, yw, zw = br
    zero = set(); need = []
    for ax, wins in ((0, xw), (1, yw), (2, zw)):
        for j, E in wins:
            for rest in itertools.product(range(9), repeat=2):
                lift = [tuple(list(rest[:ax]) + [v] + list(rest[ax:])) for v in W(j)]
                if rest in E: need.append(lift)
                else: zero.update(lift)
    act = [p for p in P3 if p not in zero]
    vid = {p: i + 1 for i, p in enumerate(act)}
    c = L.CNF(); c.new(len(act)); c.pts = act
    for p, q in PEDGES:
        if p in vid and q in vid: c.add([-vid[p], -vid[q]])
    lits = lambda S: [vid[p] for p in S if p in vid]
    c.tot_atleast(lits(P3), size)
    for T in T72: c.tot_atmost(lits(T), cap)
    for lift in need:
        c.add([vid[q] for q in lift if q in vid])
    return c
if __name__ == '__main__':
    B = branches()
    print('orbit reps', len(reps), 'branches', len(B))
