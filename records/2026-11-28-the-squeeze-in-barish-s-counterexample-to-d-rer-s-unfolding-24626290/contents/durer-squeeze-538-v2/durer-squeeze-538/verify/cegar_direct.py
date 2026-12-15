"""Direct search: does the 71-vertex cap at squeeze 2^-e have a net?  No first-order theory.
SAT proposes a cut forest; the cap is unfolded in high-precision decimal arithmetic; each overlapping
pair of faces gives the clause "some edge on the hinge path between them is cut", which is exact.
UNSAT = no net (numerical at the working precision; clauses are saved for interval certification)."""
import sys, os, json, time
from pysat.solvers import Cadical153
from unfold import faces, nbr, INT, N, edge_faces, unfold, overlaps
e = int(sys.argv[1]); budget = float(sys.argv[2]) if len(sys.argv) > 2 else 600; KMAX = 25
nv = 0
def new():
    global nv; nv += 1; return nv
Pv = {(z, w): new() for z in INT for w in sorted(nbr[z])}
Dv = {(z, x): new() for z in INT for x in INT if z != x}
sat = Cadical153()
for z in INT:
    ws = sorted(nbr[z]); sat.add_clause([Pv[z, w] for w in ws])
    for i in range(len(ws)):
        for j in range(i): sat.add_clause([-Pv[z, ws[i]], -Pv[z, ws[j]]])
    for w in ws:
        if w >= 3:
            sat.add_clause([-Pv[z, w], Dv[z, w]]); sat.add_clause([-Pv[z, w], -Dv[w, z]])
            for x in INT:
                if x != z and x != w: sat.add_clause([-Pv[z, w], -Dv[w, x], Dv[z, x]])
def cutlits(ed):
    u, v = tuple(ed); out = []
    if (u, v) in Pv: out.append(Pv[u, v])
    if (v, u) in Pv: out.append(Pv[v, u])
    return out
shared = lambda f, g: frozenset(set(faces[f]) & set(faces[g]))
learned = []; t0 = time.time(); it = 0; net = None
while time.time() - t0 < budget:
    if not sat.solve(): break
    it += 1
    model = set(l for l in sat.get_model() if l > 0)
    par = {z: next(w for w in nbr[z] if Pv[z, w] in model) for z in INT}
    tris, dpar = unfold(par, e)
    ov = overlaps(tris)
    if not ov: net = par; break
    def path(f, g):
        up = lambda a: [a] + (up(dpar[a]) if dpar[a] is not None else [])
        A, B = up(f), up(g); sB = set(B)
        i = next(k for k, a in enumerate(A) if a in sB); j = B.index(A[i])
        return A[:i+1] + B[:j][::-1]
    paths = sorted((path(f, g) for f, g in ov), key=len)[:KMAX]
    for p in paths:
        cl = sorted(set(l for a, b in zip(p, p[1:]) for l in cutlits(shared(a, b))))
        learned.append({"faces": p, "clause": cl}); sat.add_clause(cl)
    if it % 100 == 0:
        print(f"iter {it} learned {len(learned)} shortest path {len(paths[0])} {time.time()-t0:.0f}s", flush=True)
else:
    print(f"BUDGET EXHAUSTED after {it} iterations, {len(learned)} clauses"); sys.exit(2)
if net:
    print(f"NET FOUND at squeeze 2^-{e} after {it} iterations:", json.dumps(net)); json.dump(net, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "nets", f"net_e{e}.json"), "w"))
else:
    print(f"UNSAT: no net of the cap at squeeze 2^-{e}; {it} iterations, {len(learned)} clauses, {time.time()-t0:.0f}s")
    json.dump(learned, open(f"direct_e{e}.json", "w"))
