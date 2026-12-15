"""Direct unfolding of the squeezed cap in high-precision arithmetic (no first-order analysis).
Lay the 137 faces out in the plane for a given cut forest and squeeze s = 2^-e, then test every
pair of faces for intersecting interiors (separating-axis test)."""
import sys, random
from decimal import Decimal, getcontext
mpf = Decimal
sqrt = lambda x: x.sqrt()
from template_data import load
rows, faces, _ = load()
N = 71; INT = list(range(3, N))
nbr = {v: set() for v in range(N)}
for f in faces:
    for i in range(3): nbr[f[i]].add(f[(i+1) % 3]); nbr[f[(i+1) % 3]].add(f[i])
edge_faces = {}
for fi, f in enumerate(faces):
    for i in range(3):
        edge_faces.setdefault(frozenset((f[i], f[(i+1) % 3])), []).append(fi)

def unfold(par, e, prec=None):
    """par: interior vertex -> parent. squeeze 2^-e. Returns list of planar triangles, dual-tree parent."""
    getcontext().prec = int((prec or (2*e + 3000)) * 0.30103) + 10
    TOL2[0] = Decimal(2) ** (-2*(2*e + 1500))
    s = mpf(2) ** (-e)
    V = [(mpf(x) / 2**168, mpf(y) / 2**168, s * mpf(h) / 2**312) for x, y, h in rows]
    d2 = lambda a, b: sum((V[a][i]-V[b][i])**2 for i in range(3))
    cut = {frozenset((z, par[z])) for z in INT}
    pos = [None] * len(faces); dpar = {0: None}
    a, b, c = faces[0]
    L = sqrt(d2(a, b)); al = (d2(a, c) - d2(b, c)) / (2*L) + L/2
    pos[0] = {a: (mpf(0), mpf(0)), b: (L, mpf(0)), c: (al, sqrt(d2(a, c) - al*al))}
    stack = [0]
    while stack:
        fi = stack.pop(); f = faces[fi]
        for i in range(3):
            u, v = f[i], f[(i+1) % 3]; ed = frozenset((u, v))
            if ed in cut or len(edge_faces[ed]) < 2: continue
            gi = [g for g in edge_faces[ed] if g != fi][0]
            if pos[gi] is not None: continue
            w = [x for x in faces[gi] if x not in ed][0]
            pu, pv = pos[fi][u], pos[fi][v]
            ex, ey = pv[0]-pu[0], pv[1]-pu[1]; l2 = d2(u, v)
            al = ((d2(u, w) - d2(v, w)) / l2 + 1) / 2
            be = sqrt(d2(u, w) / l2 - al*al)
            # f is to the left of u->v (ccw); the neighbour lies to the right
            pos[gi] = {u: pu, v: pv, w: (pu[0] + al*ex + be*ey, pu[1] + al*ey - be*ex)}
            dpar[gi] = fi; stack.append(gi)
    assert all(p is not None for p in pos), "layout not connected"
    return [[pos[fi][x] for x in faces[fi]] for fi in range(len(faces))], dpar

TOL2 = [0]   # squared distance tolerance, set by unfold(): 2^-(2e+1500) squared
def overlap(T1, T2):
    """interiors intersect <=> no edge line of either triangle weakly separates them."""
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
    # cheap float bounding boxes cannot be used (scales to 2^-115); do all pairs exactly
    out = []
    n = len(tris)
    bb = [(min(p[0] for p in T), max(p[0] for p in T), min(p[1] for p in T), max(p[1] for p in T)) for T in tris]
    for i in range(n):
        for j in range(i):
            if bb[i][0] >= bb[j][1] or bb[j][0] >= bb[i][1] or bb[i][2] >= bb[j][3] or bb[j][2] >= bb[i][3]: continue
            if overlap(tris[i], tris[j]): out.append((j, i))
    return out

def wilson(rng):
    par = {}; intree = {0, 1, 2}
    for z0 in rng.sample(INT, len(INT)):
        path = {}; z = z0
        while z not in intree:
            path[z] = rng.choice(sorted(nbr[z])); z = path[z]
        z = z0
        while z not in intree:
            par[z] = path[z]; intree.add(z); z = path[z]
    return par

if __name__ == "__main__":
    e = int(sys.argv[1]); M = int(sys.argv[2]); rng = random.Random(7)
    import time; t0 = time.time(); bad = 0
    for k in range(M):
        par = wilson(rng); tris, _ = unfold(par, e); ov = overlaps(tris)
        if not ov: bad += 1; print("NET FOUND (no overlap):", par)
    print(f"squeeze 2^-{e}: {M} random forests, {M-bad} overlap, {bad} nets, {time.time()-t0:.0f}s, {getcontext().prec} decimal digits")
