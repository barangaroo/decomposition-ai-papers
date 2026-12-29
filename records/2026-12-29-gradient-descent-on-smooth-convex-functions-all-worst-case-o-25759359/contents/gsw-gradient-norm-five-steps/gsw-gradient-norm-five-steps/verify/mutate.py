"""Corrupt certificate data one entry at a time; both verifiers must reject every corruption and accept the originals.   mutate.py N"""
import copy, json, os, subprocess, sys, tempfile
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
import exact, check
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data"); N = int(sys.argv[1]); KEY = exact.KEYS[N][0]; C = os.path.join(HERE, "certificates"); W = tempfile.mkdtemp(); n = N+1; r = 0 if N < 5 else 4
last = "00of01" if N < 4 else "00of04" if N == 4 else "00of12"; FD = json.load(open(os.path.join(HERE, "fields.json")))
B = json.load(open(os.path.join(C, f"boxes_N{N}_{last}.json"))) if N > 2 else None; K = json.load(open(os.path.join(C, f"cones_{KEY}_{2*r}.json")))
if B: B["boxes"] = B["boxes"][:30]; B["ball"] = B["ball"][:5]
def cpp(mode, d, fd=FD):
    p, q = os.path.join(W, "x.json"), os.path.join(W, "f.json"); json.dump(d, open(p, "w")); json.dump(fd, open(q, "w"))
    t = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), f"verify{N}"), mode, q, p], capture_output=True, text=True); return "boxes inside the balls OK" in t.stdout if mode == "cover" else t.returncode == 0
def py(mode, d, fd=FD):
    """The functions of check.py on a folder that holds only the corrupted file."""
    D = os.path.join(W, "py"); os.makedirs(D, exist_ok=True); [os.remove(os.path.join(D, x)) for x in os.listdir(D)]; json.dump(fd, open(os.path.join(D, "fields.json"), "w")); check.CERT = D; exact.HERE = D; out = sys.stdout; sys.stdout = open(os.devnull, "w")
    try:
        if mode == "cover": json.dump(d, open(os.path.join(D, f"boxes_N{N}_a.json"), "w")); check.boxes(N)
        elif mode == "cones": json.dump(d, open(os.path.join(D, f"cones_{KEY}_{2*r}.json"), "w")); check.cones(KEY, [2*r])
        else: assert all(exact.Exact(k).upper() for k in exact.KEYS[N])
        return True
    except Exception: return False
    finally: sys.stdout = out
def st(o, k, v): o[k] = v
b = lambda d: d["boxes"][7]; c = lambda d: d["cones"][0]; f = lambda d: d[KEY]; neg = lambda x: [-x[0], x[1]]
BOX = [("value entry lowered", lambda d: st(b(d)["P"], -1, b(d)["P"][-1]*9//10)), ("P diagonal negative", lambda d: st(b(d)["P"], 0, -1)), ("P off-diagonal large", lambda d: st(b(d)["P"], 1, 9*b(d)["den"])), ("f raised", lambda d: st(b(d)["f"], 0, 2*b(d)["den"])),
       ("f lowered", lambda d: st(b(d)["f"], N-1, 0)), ("slope", lambda d: st(b(d)["G"][N-1], 0, 9*b(d)["den"])), ("denominator doubled", lambda d: st(b(d), "den", 2*b(d)["den"])), ("denominator zero", lambda d: st(b(d), "den", 0)), ("box enlarged", lambda d: st(b(d)["hi"], 1, b(d)["hi"][1]+2048)),
       ("empty box", lambda d: st(b(d)["hi"], 1, b(d)["lo"][1])), ("threshold q", lambda d: st(d, "q", [1, 100])), ("rho", lambda d: st(d, "rho", [1, 2])), ("scale", lambda d: st(d, "scale", 2048)), ("false ball box", lambda d: d["ball"].append([[1024]*N, [1100]*N])), ("entry missing", lambda d: b(d)["P"].pop()),
       ("float entry", lambda d: st(b(d)["P"], 0, float(b(d)["P"][0])))]
CON = [("one cone missing", lambda d: d["cones"].pop()), ("value", lambda d: st(c(d)["P1"], -1, c(d)["P1"][-1]//2)), ("beta", lambda d: st(c(d)["beta"], 0, c(d)["beta"][0]+9*c(d)["den"])), ("P1 diagonal", lambda d: st(c(d)["P1"], 0, -1)), ("phi", lambda d: st(c(d)["phi"], 0, c(d)["phi"][0]+9*c(d)["den"])), ("phi down", lambda d: st(c(d)["phi"], 0, c(d)["phi"][0]-9*c(d)["den"])),
       ("f1", lambda d: st(c(d)["f1"], 0, 9*c(d)["den"])), ("slope", lambda d: st(c(d)["G"][N-1], 0, 99*c(d)["den"])), ("sign of face", lambda d: st(d, "sign", -d["sign"])), ("rho", lambda d: st(d, "rho", [1, 8])), ("free index", lambda d: d["free"].append(99)), ("huge free index", lambda d: st(d["free"], -1, 10**6)), ("alpha", lambda d: st(c(d), "alpha", 2*c(d)["alpha"])), ("centre", lambda d: st(c(d)["u"], (r+1) % N, c(d)["u"][(r+1) % N]+8)),
       ("denominator", lambda d: st(c(d), "den", -c(d)["den"]))]
UP = [("multiplier changed", lambda d: st(f(d)["lambda"][2], 0, [1, 7])), ("multiplier negated", lambda d: st(f(d)["lambda"], 1, [neg(x) for x in f(d)["lambda"][1]])), ("pair", lambda d: st(f(d)["active"], 0, f(d)["active"][1])), ("pair reversed", lambda d: st(f(d)["active"], [p[1] >= 0 for p in f(d)["active"]].index(True), next(p for p in f(d)["active"] if p[1] >= 0)[::-1])),
      ("step", lambda d: st(f(d)["h"][0], 0, [f(d)["h"][0][0][0]*10+1, f(d)["h"][0][0][1]*10])), ("D", lambda d: st(f(d)["D"], 0, [f(d)["D"][0][0]*10+1, f(d)["D"][0][1]*10])), ("modulus", lambda d: st(f(d)["modulus"], 0, [f(d)["modulus"][0][0]+1, f(d)["modulus"][0][1]]))]
bad = tot = 0
for mode, data, M in (("cover", B, BOX), ("cones", K, CON), ("upper", FD, UP)):
    if data is None: continue
    run = [lambda d: cpp(mode, d) if mode != "upper" else cpp(mode, {}, d), lambda d: py(mode, d) if mode != "upper" else py(mode, {}, d)]
    assert run[0](data) and run[1](data), ("original rejected", mode)
    for name, g in M:
        d = copy.deepcopy(data); g(d); v = [t(d) for t in run]; tot += 1; bad += any(v)
        if any(v): print("ACCEPTED !!", mode, "-", name, "| C++", v[0], "| Python", v[1])
print(f"mutate N={N}: {tot-bad}/{tot} corruptions rejected by both programs"); sys.exit(bad > 0)
