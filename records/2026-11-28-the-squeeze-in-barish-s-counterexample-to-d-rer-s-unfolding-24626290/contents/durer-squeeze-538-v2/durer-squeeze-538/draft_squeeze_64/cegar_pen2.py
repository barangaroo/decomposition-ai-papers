"""Search for the allowance certificate (derived from verify/cegar_template.py; the docstring below describes that base search).

Claim (FlatDurer.cert_template_witness): for every rim forest `par` of the 71-vertex template,
some interior x has edgeScore(par, x) < 0, or hubWitness(par) holds.

Method: counterexample-guided SAT. The solver proposes a forest; we evaluate both tests in exact
rational arithmetic from the coordinates; a found witness is generalised to a clause that excludes
every forest sharing the facts the witness used. UNSAT = the claim. No upstream clause table,
inequality table or LRAT data is read.
"""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(_HERE, "..", "verify"))
import sys, json, time
from fractions import Fraction as F
from pysat.solvers import Cadical153
from template_data import load
BETA = F(1, 2**int(sys.argv[1]))      # error allowance per unit (curvature x path length)

rows, faces, _ = load()
N = 71; INT = range(3, N); HUB = 3
P = [(F(x, 2**168), F(y, 2**168)) for x, y, h in rows]
Z = [F(h, 2**296) for x, y, h in rows]
sub = lambda a, b: (a[0]-b[0], a[1]-b[1])
dot = lambda a, b: a[0]*b[0] + a[1]*b[1]
det = lambda a, b: a[0]*b[1] - a[1]*b[0]

nbr = {v: set() for v in range(N)}
left = {}
for f in faces:
    for i in range(3):
        u, v = f[i], f[(i+1) % 3]
        nbr[u].add(v); nbr[v].add(u); left[(u, v)] = f

def grad(f):
    d1, d2 = sub(P[f[1]], P[f[0]]), sub(P[f[2]], P[f[0]])
    h1, h2 = Z[f[1]] - Z[f[0]], Z[f[2]] - Z[f[0]]
    D = det(d1, d2)
    return ((h1*d2[1] - h2*d1[1]) / D, (h2*d1[0] - h1*d2[0]) / D)
G = {f: grad(f) for f in faces}
def kappa(z):
    s = 0
    for f in faces:
        if z in f:
            w = f[(f.index(z) + 1) % 3]
            s += det(G[left[(w, z)]], G[f])
    return s / 2
K = {z: kappa(z) for z in INT}
assert all(K[z] > 0 for z in INT), "template not strictly concave at some vertex"

l1 = lambda a: abs(a[0]) + abs(a[1])
LSTAR = sum(l1(sub(P[u], P[v])) for u in INT for v in nbr[u] if v >= 3 and u < v)   # every tree path inside a subtree is shorter
def path_len(par, x, w):
    L = 0
    while w != x: L += l1(sub(P[w], P[par[w]])); w = par[w]
    return L
# edge term: t(x, p, z) = kappa_z (P_p - P_x).(P_x - P_z)
_t = {}
def term(x, p, z):
    k = (x, p, z)
    if k not in _t:
        _t[k] = K[z] * dot(sub(P[p], P[x]), sub(P[x], P[z]))
    return _t[k]

# hub fan, recomputed from the faces (not taken from upstream's list)
def fan(c, start):
    out = [start]
    while True:
        f = left[(c, out[-1])]            # face to the left of c -> spoke
        nxt = f[(f.index(out[-1]) + 1) % 3]
        if nxt == start: return out
        out.append(nxt)
SPOKES = fan(HUB, 0)
assert SPOKES == [0, 4, 5, 1, 11, 17, 14, 15, 48, 49, 47, 16, 50, 52, 51, 2], SPOKES
ARC = [4, 5, 1, 11, 17, 14]
C = {1: [v for v in ARC if v >= 3], 2: [v for v in SPOKES if v not in ARC and v >= 3]}
gens = [sub(P[0], P[HUB]), sub(P[4], P[HUB]),
        tuple(-c for c in sub(P[14], P[HUB])), tuple(-c for c in sub(P[15], P[HUB]))]
ext = [(u, v) for u in gens for v in gens if det(u, v) > 0
       and all(det(u, g) >= 0 and det(g, v) >= 0 for g in gens)]
assert len(ext) == 1, "cone of the hub witness is not pointed with unique extreme rays"
U, V = ext[0]
J = lambda a: (-a[1], a[0])
# Phi_i(hubD) = sum over z in A_s of c[s][i][z]
c = {1: [{}, {}], 2: [{}, {}]}
for z in INT:
    m = J((K[z]*(P[z][0]-P[HUB][0]), K[z]*(P[z][1]-P[HUB][1])))
    for s, sg in ((1, 1), (2, -1)):
        c[s][0][z] = sg * det(U, m) - BETA * LSTAR * K[z] * l1(U); c[s][1][z] = sg * det(m, V) - BETA * LSTAR * K[z] * l1(V)

# ---- direct evaluation of a forest (used to test models, independent of the clause logic)
def subtree_sets(par):
    S = {x: {x} for x in INT}
    for z in INT:
        w = par[z]; seen = 0
        while w >= 3:
            S[w].add(z); w = par[w]; seen += 1
            assert seen < N, "cycle"
    return S
def evaluate(par):
    S = subtree_sets(par)
    edges = [x for x in INT if sum(term(x, par[x], z) for z in S[x]) < 0]
    s = 2 if par[HUB] in ARC else 1
    A = set()
    for v in C[s]:
        if par[v] == HUB: A |= S[v]
    phi = [sum(c[s][i][z] for z in A) for i in (0, 1)]
    return S, edges, s, A, (phi[0] > 0 and phi[1] > 0)

# ---- SAT encoding
nv = 0
def new():
    global nv; nv += 1; return nv
Pv = {(z, w): new() for z in INT for w in sorted(nbr[z])}
Dv = {(z, x): new() for z in INT for x in INT if z != x}     # x is a proper ancestor of z
PS = new()
Av = {(s, z): new() for s in (1, 2) for z in INT}
sat = Cadical153()
base = []
def add(cl): base.append(cl); sat.add_clause(cl)
for z in INT:
    ws = sorted(nbr[z])
    add([Pv[z, w] for w in ws])
    for i in range(len(ws)):
        for j in range(i):
            add([-Pv[z, ws[i]], -Pv[z, ws[j]]])
    for w in ws:
        if w >= 3:
            add([-Pv[z, w], Dv[z, w]]); add([-Pv[z, w], -Dv[w, z]])
        for x in INT:
            if x == z: continue
            if w >= 3 and x != w:
                add([-Pv[z, w], -Dv[w, x], Dv[z, x]])
                add([-Pv[z, w], -Dv[z, x], Dv[w, x]])
            elif w < 3:
                add([-Pv[z, w], -Dv[z, x]])
add([-PS] + [Pv[HUB, w] for w in ARC]);
for w in ARC: add([PS, -Pv[HUB, w]])
for s in (1, 2):
    for z in INT:
        ms = []
        for v in C[s]:
            if v == z: ms.append(Pv[v, HUB]); continue
            m = new(); ms.append(m)
            add([-m, Pv[v, HUB]]); add([-m, Dv[z, v]]); add([m, -Pv[v, HUB], -Dv[z, v]])
        add([-Av[s, z]] + ms)
        for m in ms: add([Av[s, z], -m])
print(f"vars {nv}, structural clauses {len(base)}", flush=True)

learned = []   # (kind, data, clause)
def edge_clause(x, p, S, par):
    d1 = l1(sub(P[p], P[x]))
    pin = lambda z: term(x, p, z) + K[z] * d1 * BETA * path_len(par, x, z)      # z in the subtree, path fixed
    pfree = lambda z: term(x, p, z) + K[z] * d1 * BETA * LSTAR                  # z possibly in the subtree, any path
    members = [z for z in S[x] if z != x]
    ins = sorted((z for z in members if pin(z) < 0), key=pin)
    bound = sum(pin(z) for z in ins) + sum(max(pfree(z), 0) for z in members if z not in ins)
    if bound >= 0: return None
    outs = sorted((z for z in INT if z not in S[x] and pfree(z) > 0), key=lambda z: -pfree(z))
    for z in reversed(ins[:]):
        nb = bound - pin(z) + max(pfree(z), 0)
        if nb < 0: bound = nb; ins.remove(z)
    for z in reversed(outs[:]):
        if bound + pfree(z) < 0: bound += pfree(z); outs.remove(z)
    chain = set()
    for z in ins:
        w = z
        while w != x: chain.add(w); w = par[w]
    cl = [-Pv[x, p]] + [-Pv[w, par[w]] for w in sorted(chain)] + [Dv[z, x] for z in outs]
    return ("edge", {"x": x, "p": p, "ins": ins, "chain": sorted((w, par[w]) for w in chain), "outs": outs}, cl)
def hub_clause(s, A):
    lo = [sum(c[s][i][z] for z in A if c[s][i][z] > 0) + sum(c[s][i][z] for z in INT if c[s][i][z] < 0 and z in A)
          for i in (0, 1)]
    # worst case over free z: negative coefficients in, positive out. Facts: ins (z in A), outs (z not in A)
    ins = [z for z in A if c[s][0][z] > 0 or c[s][1][z] > 0]
    outs = [z for z in INT if z not in A and (c[s][0][z] < 0 or c[s][1][z] < 0)]
    def worst(ins, outs):
        I, O = set(ins), set(outs)
        return [sum(c[s][i][z] for z in I) + sum(min(c[s][i][z], 0) for z in INT if z not in I and z not in O)
                for i in (0, 1)]
    w = worst(ins, outs); assert w[0] > 0 and w[1] > 0
    for z in sorted(ins, key=lambda z: max(c[s][0][z], c[s][1][z])):
        t = [q for q in ins if q != z]; w = worst(t, outs)
        if w[0] > 0 and w[1] > 0: ins = t
    for z in sorted(outs, key=lambda z: -min(c[s][0][z], c[s][1][z])):
        t = [q for q in outs if q != z]; w = worst(ins, t)
        if w[0] > 0 and w[1] > 0: outs = t
    cl = [(-PS if s == 2 else PS)] + [-Av[s, z] for z in ins] + [Av[s, z] for z in outs]
    return ("hub", {"s": s, "ins": sorted(ins), "outs": sorted(outs)}, cl)

t0 = time.time(); it = 0; nohit = None
while sat.solve():
    it += 1
    model = set(l for l in sat.get_model() if l > 0)
    par = {z: next(w for w in nbr[z] if Pv[z, w] in model) for z in INT}
    S, edges, s, A, hubw = evaluate(par)
    new_cl = [k for k in (edge_clause(x, par[x], S, par) for x in INT if len(S[x]) > 1) if k]
    if hubw: new_cl.append(hub_clause(s, A))
    if not new_cl:
        nohit = par; break
    for k in new_cl:
        learned.append(k); sat.add_clause(k[2])
    if it % 500 == 0:
        print(f"iter {it}  learned {len(learned)}  {time.time()-t0:.0f}s", flush=True)
if nohit:
    print("FOREST WITH NO WITNESS FOUND:", nohit); sys.exit(1)
print(f"UNSAT after {it} iterations, {len(learned)} learned clauses, {time.time()-t0:.0f}s")
json.dump({"nvars": nv, "base": base, "beta_log2": -int(sys.argv[1]), "lstar": [LSTAR.numerator, LSTAR.denominator], "learned": [{"kind": k, **d, "clause": cl} for k, d, cl in learned],
           "Pv": [[z, w, v] for (z, w), v in Pv.items()], "Dv": [[z, x, v] for (z, x), v in Dv.items()],
           "PS": PS, "Av": [[s, z, v] for (s, z), v in Av.items()]}, open(os.path.join(_HERE, f"cert_beta_{sys.argv[1]}.json"), "w"))
