"""Second, separately coded check of a path-aware certificate cert_beta_<j>.json (written by cegar_pen2.py).

Statement checked: for every rim forest of the template there is
  (edge) an interior x with parent p such that
         sum_{z in S_x, z != x} kappa_z [ d.(P_x - P_z) + beta * |d|_1 * len1_T(x, z) ] < 0,   d = P_p - P_x,
         len1_T = l1 length of the tree path from x to z;  or
  (hub)  both hub functionals stay positive after each kappa_z term is worsened by beta * LSTAR * kappa_z * |E_i|_1.
Each learned clause is re-derived in integer arithmetic (worst case over everything the clause leaves open,
using LSTAR = total l1 length of interior edges for vertices whose path is not fixed), and base + learned
is checked unsatisfiable with Glucose 4 and MiniSat 2.2."""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(_HERE, "..", "verify"))
import json, sys
from fractions import Fraction as F
from pysat.solvers import Glucose4, Minisat22
from template_data import load
rows, faces, _ = load(); j = int(sys.argv[1]); run = json.load(open(os.path.join(_HERE, f"cert_beta_{j}.json")))
BETA = F(1, 2**j); N = 71; HUB = 3; INT = list(range(3, N))
X = [r[0] for r in rows]; Y = [r[1] for r in rows]; H = [r[2] for r in rows]; S168 = 2**168
def grad(f):
    a, b, c = f; d1 = (X[b]-X[a], Y[b]-Y[a]); d2 = (X[c]-X[a], Y[c]-Y[a]); h1 = H[b]-H[a]; h2 = H[c]-H[a]
    D = d1[0]*d2[1] - d1[1]*d2[0]; return (F(h1*d2[1]-h2*d1[1], D), F(h2*d1[0]-h1*d2[0], D))
star = {z: [] for z in range(N)}; nxt = {}; nbr = {v: set() for v in range(N)}
for f in faces:
    for i in range(3):
        star[f[i]].append(f); nxt[(f[i], f[(i+1) % 3])] = f; nbr[f[i]].add(f[(i+1) % 3]); nbr[f[(i+1) % 3]].add(f[i])
def kappa(z):                        # in the same units as the search: heights /2^296, positions /2^168
    f0 = star[z][0]; order = [f0]
    while True:
        f = order[-1]; w = f[(f.index(z)+2) % 3]; g = nxt[(z, w)]
        if g == f0: break
        order.append(g)
    gs = [grad(f) for f in order]
    return sum(gs[i][0]*gs[(i+1) % len(gs)][1] - gs[i][1]*gs[(i+1) % len(gs)][0] for i in range(len(gs))) / 2 * F(S168**2, (2**296)**2)
K = {z: kappa(z) for z in INT}; assert all(k > 0 for k in K.values())
pos = lambda z: (F(X[z], S168), F(Y[z], S168))
l1 = lambda u, v: abs(pos(u)[0]-pos(v)[0]) + abs(pos(u)[1]-pos(v)[1])
LSTAR = sum(l1(u, v) for u in INT for v in nbr[u] if v >= 3 and u < v)
assert [LSTAR.numerator, LSTAR.denominator] == run["lstar"]
def dotd(x, p, z): return (pos(p)[0]-pos(x)[0])*(pos(x)[0]-pos(z)[0]) + (pos(p)[1]-pos(x)[1])*(pos(x)[1]-pos(z)[1])
Pv = {(z, w): v for z, w, v in run["Pv"]}; Dv = {(z, x): v for z, x, v in run["Dv"]}
Av = {(s, z): v for s, z, v in run["Av"]}; PS = run["PS"]
Uv = (pos(HUB)[0]-pos(14)[0], pos(HUB)[1]-pos(14)[1]); Vv = (pos(4)[0]-pos(HUB)[0], pos(4)[1]-pos(HUB)[1])
def coef(s, z):
    sg = 1 if s == 1 else -1; m = (-(pos(z)[1]-pos(HUB)[1]), pos(z)[0]-pos(HUB)[0])
    return (sg*K[z]*(Uv[0]*m[1]-Uv[1]*m[0]) - BETA*LSTAR*K[z]*(abs(Uv[0])+abs(Uv[1])),
            sg*K[z]*(m[0]*Vv[1]-m[1]*Vv[0]) - BETA*LSTAR*K[z]*(abs(Vv[0])+abs(Vv[1])))
ne = nh = 0
for L in run["learned"]:
    if L["kind"] == "edge":
        x, p, ins, outs = L["x"], L["p"], L["ins"], set(L["outs"]); par = {w: q for w, q in L["chain"]}
        assert p in nbr[x] and all(q in nbr[w] for w, q in par.items()) and x not in par
        d1 = l1(p, x); worst = 0
        for z in ins:
            ln = 0; w = z; steps = 0
            while w != x: ln += l1(w, par[w]); w = par[w]; steps += 1; assert steps < 80
            worst += K[z] * (dotd(x, p, z) + BETA * d1 * ln)
        for z in INT:
            if z != x and z not in ins and z not in outs:
                worst += max(K[z] * (dotd(x, p, z) + BETA * d1 * LSTAR), 0)
        assert worst < 0, L
        assert sorted(L["clause"]) == sorted([-Pv[x, p]] + [-Pv[w, q] for w, q in par.items()] + [Dv[z, x] for z in outs]); ne += 1
    else:
        s, ins, outs = L["s"], set(L["ins"]), set(L["outs"])
        for i in (0, 1):
            assert sum(coef(s, z)[i] for z in ins) + sum(min(coef(s, z)[i], 0) for z in INT if z not in ins and z not in outs) > 0
        assert sorted(L["clause"]) == sorted([(-PS if s == 2 else PS)] + [-Av[s, z] for z in ins] + [Av[s, z] for z in outs]); nh += 1
cnf = run["base"] + [L["clause"] for L in run["learned"]]
for Sv in (Glucose4, Minisat22):
    with Sv(bootstrap_with=cnf) as s_: assert s_.solve() is False
print(f"beta = 2^-{j}: {ne} edge and {nh} hub clauses valid; base + learned UNSAT under Glucose4 and Minisat22; LSTAR = {float(LSTAR):.6f}")
