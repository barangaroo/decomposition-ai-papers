"""Verifier 2 (separately coded): checks the file data/template_lemma_clauses.json written by cegar_template.py.

1. Every learned clause is valid: recomputed from the coordinates with integer arithmetic and a
   different formula for the curvature (shoelace area of the gradient polygon).
2. base + learned is UNSAT under two other solvers (Glucose 4, MiniSat 2.2).
3. Encoding soundness, empirically: for random rim forests (Wilson's algorithm) the true valuation
   satisfies every structural clause, each forest has a witness by direct evaluation, and each
   falsifies at least one learned clause.
"""
import json, os, random, sys
from fractions import Fraction as F
from pysat.solvers import Glucose4, Minisat22
from template_data import load
rows, faces, _ = load()
run = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "template_lemma_clauses.json")))
N = 71; HUB = 3; INT = list(range(3, N))
X = [r[0] for r in rows]; Y = [r[1] for r in rows]; H = [r[2] for r in rows]   # integers
# gradient of face f as exact fraction (units: 2^-296 / 2^-168)
def grad(f):
    a, b, c = f
    d1 = (X[b]-X[a], Y[b]-Y[a]); d2 = (X[c]-X[a], Y[c]-Y[a])
    h1 = H[b]-H[a]; h2 = H[c]-H[a]
    D = d1[0]*d2[1] - d1[1]*d2[0]
    return (F(h1*d2[1] - h2*d1[1], D), F(h2*d1[0] - h1*d2[0], D))
star = {z: [] for z in range(N)}
nxt = {}
for f in faces:
    for i in range(3):
        star[f[i]].append(f); nxt[(f[i], f[(i+1) % 3])] = f
def kappa2(z):   # twice the curvature: shoelace over gradients of the faces in ccw order around z
    f0 = star[z][0]; order = [f0]
    while True:
        f = order[-1]; w = f[(f.index(z) + 2) % 3]      # last vertex of f after z: edge w -> z is in f
        g = nxt[(z, w)]                                  # next face ccw around z shares edge z-w
        if g == f0: break
        order.append(g)
    assert len(order) == len(star[z])
    gs = [grad(f) for f in order]
    return sum(gs[i][0]*gs[(i+1) % len(gs)][1] - gs[i][1]*gs[(i+1) % len(gs)][0] for i in range(len(gs)))
K2 = {z: kappa2(z) for z in INT}
sign_ok = all(k > 0 for k in K2.values()) or all(k < 0 for k in K2.values())
assert sign_ok
if K2[3] < 0: K2 = {z: -k for z, k in K2.items()}
def t(x, p, z): return K2[z] * ((X[p]-X[x])*(X[x]-X[z]) + (Y[p]-Y[x])*(Y[x]-Y[z]))
nbr = {v: set() for v in range(N)}
for f in faces:
    for i in range(3): nbr[f[i]].add(f[(i+1) % 3]); nbr[f[(i+1) % 3]].add(f[i])
ARC = [4, 5, 1, 11, 17, 14]
spokes = sorted(nbr[HUB])
Cs = {1: [v for v in ARC if v >= 3], 2: [v for v in spokes if v not in ARC and v >= 3]}
Uv = (-(X[14]-X[HUB]), -(Y[14]-Y[HUB])); Vv = (X[4]-X[HUB], Y[4]-Y[HUB])
for g in [(X[0]-X[HUB], Y[0]-Y[HUB]), Vv, Uv, (-(X[15]-X[HUB]), -(Y[15]-Y[HUB]))]:
    assert Uv[0]*g[1]-Uv[1]*g[0] >= 0 and g[0]*Vv[1]-g[1]*Vv[0] >= 0
def coef(s, z):
    sg = 1 if s == 1 else -1
    m = (-(Y[z]-Y[HUB]), X[z]-X[HUB])                     # J (P_z - P_r)
    return (sg*K2[z]*(Uv[0]*m[1]-Uv[1]*m[0]), sg*K2[z]*(m[0]*Vv[1]-m[1]*Vv[0]))

Pv = {(z, w): v for z, w, v in run["Pv"]}; Dv = {(z, x): v for z, x, v in run["Dv"]}
Av = {(s, z): v for s, z, v in run["Av"]}; PS = run["PS"]
# 1. clause validity
ne = nh = 0
for L in run["learned"]:
    if L["kind"] == "edge":
        x, p, ins, outs = L["x"], L["p"], set(L["ins"]), set(L["outs"])
        assert p in nbr[x] and x not in ins and x not in outs
        worst = sum(t(x, p, z) for z in ins) + sum(max(t(x, p, z), 0) for z in INT if z not in ins and z not in outs and z != x)
        assert worst < 0, L
        assert sorted(L["clause"]) == sorted([-Pv[x, p]] + [-Dv[z, x] for z in ins] + [Dv[z, x] for z in outs])
        ne += 1
    else:
        s, ins, outs = L["s"], set(L["ins"]), set(L["outs"])
        for i in (0, 1):
            worst = sum(coef(s, z)[i] for z in ins) + sum(min(coef(s, z)[i], 0) for z in INT if z not in ins and z not in outs)
            assert worst > 0, L
        assert sorted(L["clause"]) == sorted([(-PS if s == 2 else PS)] + [-Av[s, z] for z in ins] + [Av[s, z] for z in outs])
        nh += 1
print(f"1. all learned clauses valid: {ne} edge, {nh} hub")
# 2. UNSAT with other solvers
cnf = run["base"] + [L["clause"] for L in run["learned"]]
for S in (Glucose4, Minisat22):
    with S(bootstrap_with=cnf) as s_:
        assert s_.solve() is False
print("2. base + learned UNSAT under Glucose4 and Minisat22")
# also: structural clauses alone are satisfiable, and learned edge clauses alone are satisfiable
with Glucose4(bootstrap_with=run["base"]) as s_: assert s_.solve()
with Glucose4(bootstrap_with=run["base"] + [L["clause"] for L in run["learned"] if L["kind"] == "edge"]) as s_:
    edge_only = s_.solve()
print("   base alone SAT; base + edge clauses only:", "SAT (hub test is needed)" if edge_only else "UNSAT")
# 3. random forests
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def wilson():
    par = {}; intree = {0, 1, 2}
    for z0 in rng.sample(INT, len(INT)):
        path = {}; z = z0
        while z not in intree:
            path[z] = rng.choice(sorted(nbr[z])); z = path[z]
        z = z0
        while z not in intree:
            par[z] = path[z]; intree.add(z); z = path[z]
    return par
allv = set(abs(l) for cl in cnf for l in cl)
M = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
for _ in range(M):
    par = wilson()
    anc = {z: set() for z in INT}
    for z in INT:
        w = par[z]
        while w >= 3: anc[z].add(w); w = par[w]
    val = {}
    for (z, w), v in Pv.items(): val[v] = (par[z] == w)
    for (z, x), v in Dv.items(): val[v] = (x in anc[z])
    val[PS] = par[HUB] in ARC
    for s in (1, 2):
        A = {z for z in INT if any(par[v] == HUB and (z == v or v in anc[z]) for v in Cs[s])}
        for z in INT: val[Av[s, z]] = z in A
    learned_ok = [all(not (val[abs(l)] == (l > 0)) for l in L["clause"]) for L in run["learned"]]
    assert any(learned_ok), "random forest not excluded by any learned clause"
    # structural clauses that mention only defined variables must hold
    for cl in run["base"]:
        if all(abs(l) in val for l in cl):
            assert any(val[abs(l)] == (l > 0) for l in cl), "structural clause violated by a true forest"
    # direct witness
    S = {x: {x} | {z for z in INT if x in anc[z]} for x in INT}
    ew = any(sum(t(x, par[x], z) for z in S[x]) < 0 for x in INT)
    s = 2 if par[HUB] in ARC else 1
    A = {z for z in INT if any(par[v] == HUB and (z == v or v in anc[z]) for v in Cs[s])}
    hw = all(sum(coef(s, z)[i] for z in A) > 0 for i in (0, 1))
    assert ew or hw
print(f"3. {M} random rim forests: each satisfies the structural clauses, has a witness, and is excluded by a learned clause")
