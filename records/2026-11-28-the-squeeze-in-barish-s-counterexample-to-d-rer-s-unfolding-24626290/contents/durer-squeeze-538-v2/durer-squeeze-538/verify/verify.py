"""Standard-library verifier.  Run:  python3 verify/verify.py

1. Data: the 71-row template is a counterclockwise stacked triangulation of the unit right triangle.
2. Template lemma, clause validity: every learned clause in data/template_lemma_clauses.json is
   re-derived from the coordinates in exact integer/rational arithmetic.  (That base + learned
   clauses are unsatisfiable needs a SAT solver: see verify_sat.py.)
3. Nets: each cut set in nets/ gives a layout of the cap (137 faces) or the solid (548 faces) in
   which no two faces overlap, in decimal arithmetic at 2e+3000 bits with tolerance 2^-(2e+1500),
   and with zero intersection area by a second routine (polygon clipping).  Numerical, not interval.
"""
import json, os, sys, time
from fractions import Fraction as F
from decimal import Decimal
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import template_data, unfold as U, solid_direct as S
t0 = time.time()
print("1. data:", template_data.check())

rows, faces, _ = template_data.load()
run = json.load(open(os.path.join(HERE, "..", "data", "template_lemma_clauses.json")))
N = 71; HUB = 3; INT = list(range(3, N))
X = [r[0] for r in rows]; Y = [r[1] for r in rows]; H = [r[2] for r in rows]
def grad(f):
    a, b, c = f
    d1 = (X[b]-X[a], Y[b]-Y[a]); d2 = (X[c]-X[a], Y[c]-Y[a]); h1 = H[b]-H[a]; h2 = H[c]-H[a]
    D = d1[0]*d2[1] - d1[1]*d2[0]
    return (F(h1*d2[1] - h2*d1[1], D), F(h2*d1[0] - h1*d2[0], D))
star = {z: [] for z in range(N)}; nxt = {}
for f in faces:
    for i in range(3): star[f[i]].append(f); nxt[(f[i], f[(i+1) % 3])] = f
def kappa2(z):
    f0 = star[z][0]; order = [f0]
    while True:
        f = order[-1]; w = f[(f.index(z) + 2) % 3]; g = nxt[(z, w)]
        if g == f0: break
        order.append(g)
    gs = [grad(f) for f in order]
    return sum(gs[i][0]*gs[(i+1) % len(gs)][1] - gs[i][1]*gs[(i+1) % len(gs)][0] for i in range(len(gs)))
K2 = {z: kappa2(z) for z in INT}; assert all(k > 0 for k in K2.values())
def t(x, p, z): return K2[z] * ((X[p]-X[x])*(X[x]-X[z]) + (Y[p]-Y[x])*(Y[x]-Y[z]))
nbr = {v: set() for v in range(N)}
for f in faces:
    for i in range(3): nbr[f[i]].add(f[(i+1) % 3]); nbr[f[(i+1) % 3]].add(f[i])
Uv = (-(X[14]-X[HUB]), -(Y[14]-Y[HUB])); Vv = (X[4]-X[HUB], Y[4]-Y[HUB])
def coef(s, z):
    sg = 1 if s == 1 else -1; m = (-(Y[z]-Y[HUB]), X[z]-X[HUB])
    return (sg*K2[z]*(Uv[0]*m[1]-Uv[1]*m[0]), sg*K2[z]*(m[0]*Vv[1]-m[1]*Vv[0]))
Pv = {(z, w): v for z, w, v in run["Pv"]}; Dv = {(z, x): v for z, x, v in run["Dv"]}
Av = {(s, z): v for s, z, v in run["Av"]}; PS = run["PS"]; ne = nh = 0
for L in run["learned"]:
    if L["kind"] == "edge":
        x, p, ins, outs = L["x"], L["p"], set(L["ins"]), set(L["outs"])
        assert p in nbr[x] and x not in ins and x not in outs
        worst = sum(t(x, p, z) for z in ins) + sum(max(t(x, p, z), 0) for z in INT if z not in ins and z not in outs and z != x)
        assert worst < 0
        assert sorted(L["clause"]) == sorted([-Pv[x, p]] + [-Dv[z, x] for z in ins] + [Dv[z, x] for z in outs]); ne += 1
    else:
        s, ins, outs = L["s"], set(L["ins"]), set(L["outs"])
        for i in (0, 1):
            assert sum(coef(s, z)[i] for z in ins) + sum(min(coef(s, z)[i], 0) for z in INT if z not in ins and z not in outs) > 0
        assert sorted(L["clause"]) == sorted([(-PS if s == 2 else PS)] + [-Av[s, z] for z in ins] + [Av[s, z] for z in outs]); nh += 1
print(f"2. template lemma: all {ne + nh} learned clauses valid ({ne} edge, {nh} hub); {len(run['base'])} structural clauses")

def area2(P): return sum(P[i][0]*P[(i+1) % len(P)][1] - P[(i+1) % len(P)][0]*P[i][1] for i in range(len(P)))
def clip(Sp, T):
    out = Sp
    if area2(T) < 0: T = T[::-1]
    for i in range(3):
        a, b = T[i], T[(i+1) % 3]; inp, out = out, []
        side = lambda p: (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])
        for j in range(len(inp)):
            p, q = inp[j], inp[(j+1) % len(inp)]; sp, sq = side(p), side(q)
            if sp >= 0: out.append(p)
            if (sp > 0 and sq < 0) or (sp < 0 and sq > 0):
                tt = sp / (sp - sq); out.append((p[0] + tt*(q[0]-p[0]), p[1] + tt*(q[1]-p[1])))
        if not out: return []
    return out
def max_ratio(tris):
    worst = Decimal(0)
    bb = [(min(p[0] for p in T), max(p[0] for p in T), min(p[1] for p in T), max(p[1] for p in T)) for T in tris]
    for i in range(len(tris)):
        for j in range(i):
            if bb[i][0] >= bb[j][1] or bb[j][0] >= bb[i][1] or bb[i][2] >= bb[j][3] or bb[j][2] >= bb[i][3]: continue
            P = clip(tris[i], tris[j])
            if len(P) >= 3: worst = max(worst, abs(area2(P)) / min(abs(area2(tris[i])), abs(area2(tris[j]))))
    return worst
nets = os.path.join(HERE, "..", "nets")
# positive control: the cut forest "parent = smallest neighbour" must be reported as overlapping by both routines
ctl = {z: min(U.nbr[z]) for z in U.INT}
tris, _ = U.unfold(ctl, 0); ov = U.overlaps(tris); r = max_ratio(tris)
assert ov and r > Decimal(10) ** -300
print(f"3. control (a cut forest that is not a net, squeeze 1): {len(ov)} overlapping pairs, largest intersection-area ratio {r:.1E}")
for e in (0, 16, 20):
    par = {int(k): v for k, v in json.load(open(os.path.join(nets, f"net_e{e}.json"))).items()}
    for z in U.INT:
        assert par[z] in U.nbr[z]; w = z; n = 0
        while w >= 3: w = par[w]; n += 1; assert n < 80
    tris, _ = U.unfold(par, e); ov = U.overlaps(tris); r = max_ratio(tris)
    assert not ov and r < Decimal(10) ** -300
    print(f"3. cap, squeeze 2^-{e}: 137 faces laid out, 0 overlapping pairs, largest intersection-area ratio {r:.1E}")
for e in (0, 8, 16):
    d = json.load(open(os.path.join(nets, f"solid_net_e{e}.json"))); par = {int(k): v for k, v in d["par"].items()}
    assert set(par) == set(range(1, 276))
    for z in par:
        assert par[z] in S.nbr[z]; w = z; n = 0
        while w != 0: w = par[w]; n += 1; assert n < 300
    tris, _ = S.unfold({frozenset((z, par[z])) for z in par}, e); ov = S.overlaps(tris); r = max_ratio(tris)
    assert not ov and r < Decimal(10) ** -300
    print(f"3. solid, squeeze 2^-{e}: 548 faces laid out, 0 overlapping pairs, largest intersection-area ratio {r:.1E}")
print(f"ALL CHECKS PASSED in {time.time()-t0:.0f} s")
