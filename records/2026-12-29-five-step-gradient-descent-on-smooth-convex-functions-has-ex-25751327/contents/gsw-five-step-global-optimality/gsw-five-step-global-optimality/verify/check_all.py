"""Recheck the stored five-step certificates from disk, exactly.

  check_all.py boxes PART PARTS     Lemma 7 for every stored box (integers); collar boxes lie in the closed ball (number field)
  check_all.py cones FACE... | all  Lemma 8 for every stored cone (number field), and the cubes of each face partition it
The cover of the rest of [0,4096]^5 and the exterior are checked by cover_exact.py 5 exact.
"""
import glob, json, os, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
from itertools import product
from core import CERT, QS, SC, Exact, check_json, exact_check
N, KEY, RHO = 5, "N5", Fr(5, 64); ex = Exact(KEY)
assert (ex.nf.rat(QS[N])-ex.C).sign() > 0
if sys.argv[1] == "boxes":
    part, parts = int(sys.argv[2]), int(sys.argv[3]); nb = nc = 0; side = {}
    def ok(m, x, lower):                              # h_m - rho <= x/SC, resp. x/SC <= h_m + rho
        if (m, x, lower) not in side:
            d = ex.nf.rat(Fr(x, SC))-ex.h[m]; side[m, x, lower] = ((d+RHO) if lower else (ex.nf.rat(RHO)-d)).sign() >= 0
        return side[m, x, lower]
    files = sorted(glob.glob(os.path.join(CERT, "boxes_N5_*of*.json"))); assert len(files) == 12 and 0 <= part < parts <= 12, "box files"
    for k, fn in enumerate(files):
        if k % parts != part: continue
        d = json.load(open(fn)); assert (d["N"], d["scale"], Fr(*d["q"]), Fr(*d["rho"])) == (N, SC, QS[N], RHO)
        for c in d["boxes"]:
            assert len(c["Q"]) == (N+1)*(N+2)//2; Q = [[0]*(N+1) for _ in range(N+1)]; it = iter(c["Q"])
            for r in range(N+1):
                for s in range(r, N+1): Q[r][s] = Q[s][r] = next(it)
            assert exact_check(N, c["lo"], c["hi"], QS[N], c["piv"], c["vden"], c["v"], c["den"], Q, c["f"], c["G"]), (fn, c["lo"]); nb += 1
        for lo, hi in d["collar"]:
            assert all(ok(m, lo[m], True) and ok(m, hi[m], False) for m in range(N)), (fn, lo, hi); nc += 1
    assert nb > 0; print(json.dumps(dict(part=part, parts=parts, boxes_ok=nb, collar_boxes_ok=nc)))
else:
    faces = list(range(2*N)) if sys.argv[2:] == ["all"] else [int(a) for a in sys.argv[2:]]; assert faces, "no face given"
    for face in faces:
        d = json.load(open(os.path.join(CERT, f"cones_{KEY}_{face}.json"))); r, sg = face//2, (-1, 1)[face % 2]
        assert (d["key"], d["coord"], d["sign"], Fr(*d["rho"]), d["scale"], d["free"]) == (KEY, r, sg, RHO, 64, ex.free)
        S = {}
        for c in d["cones"]:
            assert type(c["alpha"]) is int and c["alpha"] > 0 and c["den"] > 0 and len(c["beta"]) == len(ex.free) and len(c["Q1"]) == 20
            assert c["u"][r] == 64*sg and (tuple(c["u"]), c["alpha"]) not in S; S[tuple(c["u"]), c["alpha"]] = 1
            e = check_json(ex, r, [Fr(a, 64) for a in c["u"]], Fr(c["alpha"], 64), RHO, c); assert e is None, (face, c["u"], e)
        root = [0]*N; root[r] = 64*sg; st = [(tuple(root), 64)]; used = 0; o = [m for m in range(N) if m != r]
        while st:
            u, a = st.pop()
            if (u, a) in S: used += 1; continue
            assert a > 1, ("face not covered", face, u)
            for s in product((-1, 1), repeat=N-1):
                v = list(u)
                for m, b in zip(o, s): v[m] += b*(a//2)
                st.append((tuple(v), a//2))
        assert used == len(S)
        print(json.dumps(dict(face=face, cones_ok=len(S), partition=True)), flush=True)
    if faces == list(range(2*N)): print("cones: all ten faces complete")
