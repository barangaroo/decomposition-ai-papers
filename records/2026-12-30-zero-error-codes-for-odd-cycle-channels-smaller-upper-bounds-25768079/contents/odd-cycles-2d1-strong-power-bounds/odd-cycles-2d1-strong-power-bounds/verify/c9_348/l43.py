"""Cases of Lemma 5 of the paper (the bridge lemma; file name kept from the first draft). WLOG Ta = T0 (Aut transitive on templates, checked in group.py) and Tb = one representative
of each Stab(T0)-orbit (6 orbits). |W| >= 77 forces a full (18-point) window on every axis. Translations preserving T0 and Tb
(lattice Lam) move the x- and y-window positions (px, py) to a representative of Z_9^2 / proj(Lam). Projections E (of the x-window,
coords y,z) and F (of the y-window, coords x,z) are maximum sets of C_9^2; tube rule on the tube x in {px,px+1}, y in {py,py+1}."""
import itertools, c9lib as L, group as G, lemmas as M
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from c9sq import S18
P3 = L.pts(3); idx = M.idx
stab = [g for g in G.maps() if G.img(g, M.T0) == M.T0]
rem = set(M.OTHERS); REPS = []
while rem:
    t = min(rem, key=sorted); o = {G.img(g, t) for g in stab}; rem -= o; REPS.append(t)
def lam(Tb):
    return [t for t in itertools.product(range(9), repeat=3)
            if G.img(((0, 1, 2), (1, 1, 1), t), M.T0) == M.T0 and G.img(((0, 1, 2), (1, 1, 1), t), Tb) == Tb]
BR = []
for r, Tb in enumerate(REPS):
    pl = {(t[0], t[1]) for t in lam(Tb)}
    seen = set(); pos = []
    for a in itertools.product(range(9), repeat=2):
        if a in seen: continue
        cls = {((a[0] + u) % 9, (a[1] + v) % 9) for u, v in pl}; seen |= cls; pos.append(a)
    for px, py in pos:
        W = lambda j: (j % 9, (j + 1) % 9)
        for E in S18:
            mE = sorted(e[1] for e in E if e[0] in W(py))
            for F in S18:
                if sorted(f[1] for f in F if f[0] in W(px)) == mE:
                    BR.append((r, px, py, E, F))
def outside_groups(k):
    """Counting step. In case k, the 18 pairs {(px,y,z),(px+1,y,z)}, (y,z) in E, and the 14 pairs {(x,py,z),(x,py+1,z)},
    (x,z) in F with x outside {px,px+1}, are pairwise disjoint and each contains exactly one word of W. Count those pairs that
    lie entirely outside T0 u Tb: each gives a word of W outside T0 u Tb. Since |W| <= alpha(C_9^3) = 81 and
    |W cap (T0 u Tb)| >= 68, at most 13 words of W lie outside, so a count above 13 refutes the case."""
    r, px, py, E, F = BR[k]; U = M.T0 | REPS[r]
    Wj = lambda j: (j % 9, (j + 1) % 9)
    groups = [[(x, y, z) for x in Wj(px)] for (y, z) in E]
    groups += [[(x, y, z) for y in Wj(py)] for (x, z) in F if x not in Wj(px)]
    assert len(groups) == 32 and len({p for g in groups for p in g}) == 64
    return sum(1 for g in groups if all(p not in U for p in g))
def build(k, size=77, na=36, nb=32, nu=68):
    """Formula for case k. Words that the two full windows exclude are dropped (they are absent from every set in the case);
    a variable for each remaining word; c.pts[v-1] is the word of variable v."""
    r, px, py, E, F = BR[k]; Tb = REPS[r]
    zero = set(); need = []
    for ax, j, Gs in ((0, px, E), (1, py, F)):
        for rest in itertools.product(range(9), repeat=2):
            lift = [tuple(list(rest[:ax]) + [v] + list(rest[ax:])) for v in (j % 9, (j + 1) % 9)]
            if rest in Gs: need.append(lift)
            else: zero.update(lift)
    act = [p for p in P3 if p not in zero]
    vid = {p: i + 1 for i, p in enumerate(act)}
    c = L.CNF(); c.new(len(act)); c.pts = act
    for p, q in M.EDGES:
        if p in vid and q in vid: c.add([-vid[p], -vid[q]])
    lits = lambda S: [vid[p] for p in S if p in vid]
    c.tot_atleast(lits(P3), size)
    c.tot_atleast(lits(M.T0), na)
    c.tot_atleast(lits(Tb), nb)
    c.tot_atleast(lits(M.T0 | Tb), nu)
    for lift in need:
        c.add([vid[q] for q in lift if q in vid])     # an empty clause here would make the case trivially impossible
    return c
if __name__ == '__main__':
    import collections
    print('reps', [len(t & M.T0) for t in REPS], 'lattice sizes', [len(lam(t)) for t in REPS])
    print('branches', len(BR), collections.Counter(b[0] for b in BR))


# ---- refinement by a full window on the third coordinate (used for the cases the count above does not refute) ----
def zsubcases(k):
    """All (pz, Ez): a full window x3 in {pz,pz+1} with projection Ez (coords x1,x2), a maximum set of C_9^2, satisfying the
    tube rule with the two windows of case k. Every W of case k has such a window (162 - 2|W| <= 8 < 9)."""
    r, px, py, E, F = BR[k]
    Wj = lambda j: (j % 9, (j + 1) % 9)
    out = []
    for pz in range(9):
        mx = sorted(e[0] for e in E if e[1] in Wj(pz))      # x-window (y,z): y values on the tube z in {pz,pz+1}
        my = sorted(f[0] for f in F if f[1] in Wj(pz))      # y-window (x,z): x values on the tube z in {pz,pz+1}
        for G in S18:
            if sorted(g[1] for g in G if g[0] in Wj(px)) == mx and sorted(g[0] for g in G if g[1] in Wj(py)) == my:
                out.append((pz, G))
    return out
def outside_groups_z(k, pz, G):
    """Counting step with three windows: the pairs of outside_groups plus the pairs {(x,y,pz),(x,y,pz+1)}, (x,y) in G with
    x outside {px,px+1} and y outside {py,py+1}; all pairwise disjoint, each with exactly one word of W."""
    r, px, py, E, F = BR[k]; U = M.T0 | REPS[r]
    Wj = lambda j: (j % 9, (j + 1) % 9)
    groups = [[(x, y, z) for x in Wj(px)] for (y, z) in E]
    groups += [[(x, y, z) for y in Wj(py)] for (x, z) in F if x not in Wj(px)]
    groups += [[(x, y, z) for z in Wj(pz)] for (x, y) in G if x not in Wj(px) and y not in Wj(py)]
    pts = [p for g in groups for p in g]
    assert len(pts) == len(set(pts))
    return sum(1 for g in groups if all(p not in U for p in g))
def build_z(k, pz, G):
    """Formula of case k with the third full window added (same conventions as build)."""
    c0 = build(k)
    vid = {p: i + 1 for i, p in enumerate(c0.pts)}
    Wj = lambda j: (j % 9, (j + 1) % 9)
    for (x, y) in itertools.product(range(9), repeat=2):
        lift = [(x, y, z) for z in Wj(pz)]
        if (x, y) in G: c0.add([vid[q] for q in lift if q in vid])
        else:
            for q in lift:
                if q in vid: c0.add([-vid[q]])
    return c0
def certify_zsplit(k, solve):
    """Refute case k through its third-window subcases: each subcase is refuted by the count or by `solve`
    (drive.solve: CaDiCaL LRAT proof checked by cake_lpr). Returns the record of the case."""
    subs = []
    for i, (pz, G) in enumerate(zsubcases(k)):
        gi = S18.index(G)
        if outside_groups_z(k, pz, G) > 13:
            subs.append(dict(pz=pz, G=gi, method='count'))
        else:
            r = solve(('l43z_%d' % k, i, lambda _i, pz=pz, G=G: build_z(k, pz, G)))
            assert r['ok'], (k, pz, gi, r)
            subs.append(dict(pz=pz, G=gi, method='sat', cnf_sha=r['cnf_sha'], solve_s=r['solve_s'], check_s=r['check_s']))
    return dict(claim='l43', k=k, ok=True, method='zsplit', subcases=subs,
                solve_s=round(sum(s.get('solve_s', 0) for s in subs), 2), check_s=round(sum(s.get('check_s', 0) for s in subs), 2))
