"""Direct search on the full 276-vertex solid at vertical squeeze 2^-e: is there a net?
Cut set = spanning tree of the edge graph (SAT, rooted at vertex 0); layout in decimal arithmetic;
each overlapping pair gives the exact clause "some edge on their hinge path is cut"."""
import sys, os, json, time
from decimal import Decimal, getcontext
HERE = os.path.dirname(os.path.abspath(__file__))
_d = json.load(open(os.path.join(HERE, "..", "data", "solid.json")))
rows = [tuple(int(v) for v in r) for r in _d["rows"]]
faces = [tuple(f) for f in _d["faces"]]
N = len(rows); assert N == 276 and len(faces) == 548, (N, len(faces))
nbr = {v: set() for v in range(N)}; edge_faces = {}
for fi, f in enumerate(faces):
    for i in range(3):
        u, v = f[i], f[(i+1) % 3]; nbr[u].add(v); nbr[v].add(u)
        edge_faces.setdefault(frozenset((u, v)), []).append(fi)
assert all(len(v) == 2 for v in edge_faces.values()) and len(edge_faces) == 822

def unfold(cut, e):
    getcontext().prec = int((2*e + 3000) * 0.30103) + 10
    TOL2[0] = Decimal(2) ** (-2*(2*e + 1500))
    s = Decimal(2) ** (-e)
    V = [(Decimal(x) / 2**168, Decimal(y) / 2**168, s * Decimal(z) / 2**312) for x, y, z in rows]
    d2 = lambda a, b: sum((V[a][i]-V[b][i])**2 for i in range(3))
    pos = [None] * len(faces); dpar = {0: None}
    a, b, c = faces[0]
    L = d2(a, b).sqrt(); al = (d2(a, c) - d2(b, c)) / (2*L) + L/2
    pos[0] = {a: (Decimal(0), Decimal(0)), b: (L, Decimal(0)), c: (al, (d2(a, c) - al*al).sqrt())}
    stack = [0]
    while stack:
        fi = stack.pop(); f = faces[fi]
        for i in range(3):
            u, v = f[i], f[(i+1) % 3]; ed = frozenset((u, v))
            if ed in cut: continue
            gi = [g for g in edge_faces[ed] if g != fi][0]
            if pos[gi] is not None: continue
            w = [x for x in faces[gi] if x not in ed][0]; t = f[(i+2) % 3]
            pu, pv, pt = pos[fi][u], pos[fi][v], pos[fi][t]
            ex, ey = pv[0]-pu[0], pv[1]-pu[1]; l2 = d2(u, v)
            al = ((d2(u, w) - d2(v, w)) / l2 + 1) / 2; be = (d2(u, w) / l2 - al*al).sqrt()
            side = ex*(pt[1]-pu[1]) - ey*(pt[0]-pu[0])      # >0: f's third vertex is left of u->v
            sg = -1 if side > 0 else 1                       # neighbour goes to the other side
            pos[gi] = {u: pu, v: pv, w: (pu[0] + al*ex - sg*be*ey, pu[1] + al*ey + sg*be*ex)}
            dpar[gi] = fi; stack.append(gi)
    assert all(p is not None for p in pos)
    return [[pos[fi][x] for x in faces[fi]] for fi in range(len(faces))], dpar

TOL2 = [0]   # squared distance tolerance, set by unfold(): 2^-(2e+1500) squared
def overlap(T1, T2):
    for A, B in ((T1, T2), (T2, T1)):
        for i in range(3):
            p, q, r = A[i], A[(i+1) % 3], A[(i+2) % 3]
            nx, ny = -(q[1]-p[1]), q[0]-p[0]
            sr = nx*(r[0]-p[0]) + ny*(r[1]-p[1])
            vals = [nx*(t[0]-p[0]) + ny*(t[1]-p[1]) for t in B]
            n2 = (nx*nx + ny*ny) * TOL2[0]      # penetration below the tolerance does not count
            if sr > 0 and all(x <= 0 or x*x <= n2 for x in vals): return False
            if sr < 0 and all(x >= 0 or x*x <= n2 for x in vals): return False
    return True
def overlaps(tris):
    bb = [(min(p[0] for p in T), max(p[0] for p in T), min(p[1] for p in T), max(p[1] for p in T)) for T in tris]
    order = sorted(range(len(tris)), key=lambda i: bb[i][0]); out = []
    for a in range(len(order)):
        i = order[a]
        for b in range(a+1, len(order)):
            j = order[b]
            if bb[j][0] >= bb[i][1]: break
            if bb[i][2] >= bb[j][3] or bb[j][2] >= bb[i][3]: continue
            if overlap(tris[i], tris[j]): out.append((i, j))
    return out

if __name__ == "__main__":
    from pysat.solvers import Cadical153
    e = int(sys.argv[1]); budget = float(sys.argv[2]); KMAX = 40
    nv = 0
    def new():
        global nv; nv += 1; return nv
    NR = range(1, N)
    Pv = {(z, w): new() for z in NR for w in sorted(nbr[z])}
    Dv = {(z, x): new() for z in NR for x in NR if z != x}
    sat = Cadical153()
    for z in NR:
        ws = sorted(nbr[z]); sat.add_clause([Pv[z, w] for w in ws])
        for i in range(len(ws)):
            for j in range(i): sat.add_clause([-Pv[z, ws[i]], -Pv[z, ws[j]]])
        for w in ws:
            if w != 0:
                sat.add_clause([-Pv[z, w], Dv[z, w]]); sat.add_clause([-Pv[z, w], -Dv[w, z]])
                for x in NR:
                    if x != z and x != w: sat.add_clause([-Pv[z, w], -Dv[w, x], Dv[z, x]])
    def cutlits(ed):
        u, v = tuple(ed); return [Pv[k] for k in ((u, v), (v, u)) if k in Pv]
    shared = lambda f, g: frozenset(set(faces[f]) & set(faces[g]))
    t0 = time.time(); it = 0; nl = 0
    while time.time() - t0 < budget:
        if not sat.solve(): print(f"UNSAT: no net of the solid at 2^-{e}; {it} iterations, {nl} clauses"); break
        it += 1
        model = set(l for l in sat.get_model() if l > 0)
        par = {z: next(w for w in nbr[z] if Pv[z, w] in model) for z in NR}
        tris, dpar = unfold({frozenset((z, par[z])) for z in NR}, e)
        ov = overlaps(tris)
        if not ov:
            print(f"NET FOUND for the solid at squeeze 2^-{e} after {it} iterations, {time.time()-t0:.0f}s")
            json.dump({"par": par, "e": e}, open(f"solid_net_e{e}.json", "w")); break
        def up(a):
            out = [a]
            while dpar[out[-1]] is not None: out.append(dpar[out[-1]])
            return out
        ps = []
        for f, g in ov:
            A, B = up(f), up(g); sB = {b: k for k, b in enumerate(B)}
            i = next(k for k, a in enumerate(A) if a in sB); ps.append(A[:i+1] + B[:sB[A[i]]][::-1])
        for p in sorted(ps, key=len)[:KMAX]:
            sat.add_clause(sorted(set(l for a, b in zip(p, p[1:]) for l in cutlits(shared(a, b))))); nl += 1
        if it % 50 == 0: print(f"iter {it} clauses {nl} overlaps {len(ov)} {time.time()-t0:.0f}s", flush=True)
    else:
        print(f"BUDGET EXHAUSTED after {it} iterations, {nl} clauses")
