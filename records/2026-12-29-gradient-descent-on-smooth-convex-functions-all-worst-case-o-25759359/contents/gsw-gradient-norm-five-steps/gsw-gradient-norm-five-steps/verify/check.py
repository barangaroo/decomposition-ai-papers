"""First program: checks of Lemmas 2, 7, 9 and of the ball boxes of Lemma 10 of the paper.   check.py upper | boxes N [PART PARTS] | cones KEY [FACE...]"""
import glob, json, os, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
from exact import Exact, HERE, KEYS, QS, SC, box_check
CERT = os.path.join(HERE, "certificates"); RHO = Fr(5, 64)
def boxes(N, part=0, parts=1):
    n = b = seen = 0; H = [Exact(k) for k in KEYS[N]]; fs = sorted(glob.glob(os.path.join(CERT, f"boxes_N{N}_*.json"))); assert fs, "no box files"
    for fn in fs:
        d = json.load(open(fn)); assert (d["N"], d["scale"], Fr(*d["q"]), Fr(*d["rho"])) == (N, SC, QS[N], RHO)
        for c in d["boxes"]:
            n += 1
            if n % parts == part: seen += 1; assert box_check(N, c["lo"], c["hi"], QS[N], c["den"], c["P"], c["f"], c["G"]), ("box", fn, c["lo"], c["hi"])
        for lo, hi in d["ball"]:
            b += 1; R = lambda x: x.nf.rat
            assert any(all((ex.nf.rat(Fr(l, SC)+RHO)-h).sign() >= 0 and (h-ex.nf.rat(Fr(u, SC)-RHO)).sign() >= 0 for l, u, h in zip(lo, hi, ex.h)) for ex in H), ("ball", lo, hi)
    print(f"N={N} part {part}/{parts}: {seen} of {n} Gram boxes checked, {b} ball boxes: OK", flush=True)
def cones(key, faces=None):
    ex = Exact(key); ex.face(); N = ex.N; tot = 0
    for face in (range(2*N) if not faces else faces):
        d = json.load(open(os.path.join(CERT, f"cones_{key}_{face}.json"))); r, sg = face//2, (-1, 1)[face % 2]
        assert (d["key"], Fr(*d["rho"]), d["coord"], d["sign"], d["scale"], d["free"]) == (key, RHO, r, sg, 64, ex.free); S = {}
        for c in d["cones"]:
            u, al = [Fr(a, 64) for a in c["u"]], Fr(c["alpha"], 64); assert u[r] == sg; e = ex.cone_check(r, u, al, RHO, c); assert e is None, ("cone", key, face, c["u"], e); S[tuple(c["u"]), c["alpha"]] = 0
        o = [m for m in range(N) if m != r]
        def cover(u, a):                                                         # the cube is stored, or its 2^(N-1) halves are covered
            if (tuple(u), a) in S: S[tuple(u), a] += 1; return
            assert a % 2 == 0, ("face not covered", key, face, u)
            for s in range(2**(N-1)):
                v = list(u)
                for k, m in enumerate(o): v[m] += a//2*(1 if s >> k & 1 else -1)
                cover(v, a//2)
        u = [0]*N; u[r] = 64*sg; cover(u, 64); assert all(x == 1 for x in S.values()); tot += len(S)
    print(f"{key} faces {'all' if not faces else faces}: {tot} cones: OK", flush=True)
def closed(ex):
    """The closed forms of Section 2 (all steps are positive: Exact.__init__)."""
    h, o = ex.h, ex.o; eq = lambda a, b: (a-b).is_zero(); R = lambda *a: ex.nf.rat(Fr(*a)); two = R(2)
    if ex.N == 2: x = h[0]*4-R(3); return eq(h[1]*h[1], two) and x.sign() > 0 and eq(x*x, R(9)+h[1]*8)
    if ex.N == 3: return eq(h[0], R(3, 2)) and eq(h[2]*h[2], two) and eq(h[1], o+h[2])
    if ex.N == 5: return eq(h[0], R(3, 2)) and eq(h[2]*h[2], two) and eq(h[4], h[2]) and eq(h[3], two) and eq(h[1]*h[1], R(7)+h[2]*4)
    r, b = (h[2], h[3]) if ex.key == "N4_A" else (h[3], h[2]); c, al, y = h[1], r-o, b-o; z = c-o; a2 = (o+r+b).inv()
    return eq(h[0], R(3, 2)) and eq(r*r, two) and y.sign() > 0 and eq(al*y*y+(al+o)*y, o) and z.sign() > 0 and eq(a2*z*z*Fr(1, 2)+a2*z, o)
def basic(ex):
    """h* is basic and g-composable: split by the joins. Rates 1/(1+sum) (s) and 1/(1+2 sum) (f, g); y = mu-1 > 0 solves al be y^2+(al+be) y = 1 (s-join), 2 al be y^2+al y = 1 (g-join)."""
    o = ex.o; sm = lambda v: sum(v, ex.z)
    def S(v):
        if not v: return "[]"
        for k in range(len(v)):
            a, b, y = v[:k], v[k+1:], v[k]-o; al, be = (o+sm(a)).inv(), (o+sm(b)).inv()
            if y.sign() > 0 and (al*be*y*y+(al+be)*y-o).is_zero() and S(a) and S(b): return f"({S(a)} s {S(b)})"
    def G(v):
        if not v: return "[]"
        for k in range(len(v)):
            b, a, y = v[:k], v[k+1:], v[k]-o; al, be = (o+sm(a)).inv(), (o+sm(b)*2).inv()
            if y.sign() > 0 and (al*be*y*y*2+al*y-o).is_zero() and G(b) and S(a): return f"({G(b)} g {S(a)})"
    return G(list(ex.h))
if __name__ == "__main__":
    a = sys.argv
    if a[1] == "upper":
        for ks in KEYS.values():
            for k in ks: ex = Exact(k); assert ex.upper() and closed(ex), k; [ex.nf.refine_root_interval() for _ in range(80)]; print(k, "D =", round(float(sum(float(c)*float(ex.nf.lo)**i for i, c in enumerate(ex.D.c))), 12), "identity with", len(ex.act), "positive multipliers: OK"); g = basic(ex); assert g; print(k, "basic and g-composable:", g)
    elif a[1] == "boxes": boxes(int(a[2]), *map(int, a[3:]))
    elif a[1] == "cones": cones(a[2], list(map(int, a[3:])))
    else: sys.exit("unknown mode")
