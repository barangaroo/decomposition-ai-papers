"""Corrupt certificate files one entry at a time; the C++ verifier must reject every one. Usage: mutate.py WORKDIR BOXFILE CONEFILE"""
import sys
if not __debug__: sys.exit("refusing to run under python -O")
import copy, json, os, subprocess, sys
W, bf, cf = sys.argv[1:4]; GR = "../certificates/obsf_exact_gram_certificates.json"
def run(mode, d):
    p = os.path.join(W, "mut.json"); json.dump(d, open(p, "w")); r = subprocess.run(["./verify", mode, p], capture_output=True, text=True); return r.returncode, r.stdout.strip()[:110]
B, C, G = json.load(open(bf)), json.load(open(cf)), json.load(open(GR)); B["boxes"] = B["boxes"][:40]; C0 = C["cones"]
for m, d in (("boxes", B), ("cones", C), ("upper", G)): r = run(m, d); assert r[0] == 0, r; print("original accepted:", r[1])
b = lambda d: d["boxes"][7]; c = lambda d: d["cones"][3]
def st(o, k, v): o[k] = v
M = [("boxes", "value entry of f lowered", lambda d: st(b(d)["f"], 5, b(d)["f"][5]-b(d)["den"]//50)), ("boxes", "Q diagonal negative", lambda d: st(b(d)["Q"], 6, -1)),
     ("boxes", "Q00 changed", lambda d: st(b(d)["Q"], 0, b(d)["Q"][0]+1)), ("boxes", "box enlarged", lambda d: st(b(d)["hi"], 3, b(d)["hi"][3]+1024)),
     ("boxes", "kernel vector", lambda d: st(b(d)["v"], 2, b(d)["v"][2]+b(d)["vden"]//2)), ("boxes", "slope", lambda d: st(b(d)["G"][5], 0, 9*b(d)["den"])),
     ("boxes", "pivot 0", lambda d: st(b(d), "piv", 0)), ("boxes", "threshold q", lambda d: st(d, "q", [2, 100])), ("boxes", "false ball box", lambda d: d["collar"].append([[1024]*5, [1100]*5])),
     ("cones", "one cone missing", lambda d: d["cones"].pop()), ("cones", "cone twice", lambda d: d["cones"].append(d["cones"][0])), ("cones", "value", lambda d: st(c(d)["f1"], 5, c(d)["f1"][5]-c(d)["den"]//50)),
     ("cones", "beta", lambda d: st(c(d)["beta"], 0, c(d)["beta"][0]+c(d)["den"])), ("cones", "Q1 diagonal", lambda d: st(c(d)["Q1"], 5, -1)), ("cones", "phi", lambda d: st(c(d)["phi"], 0, c(d)["phi"][0]+c(d)["den"])),
     ("cones", "slope", lambda d: st(c(d)["G"][5], 0, 9*c(d)["den"])), ("cones", "sign of face", lambda d: st(d, "sign", -d["sign"])), ("cones", "rho", lambda d: st(d, "rho", [1, 8])), ("cones", "extra free index", lambda d: d["free"].append(25)), ("cones", "huge free index", lambda d: st(d["free"], 9, 10**6)), ("cones", "u = -2^63", lambda d: st(c(d)["u"], 0, -2**63)), ("cones", "alpha", lambda d: st(c(d), "alpha", 2*c(d)["alpha"])),
     ("upper", "multiplier", lambda d: st(d["schedules"]["N5"]["multipliers_lambda"][2], 0, [1, 2])), ("upper", "pair", lambda d: st(d["schedules"]["N5"]["active_pairs"], 0, [1, 0])), ("upper", "w", lambda d: st(d["schedules"]["N5"]["rank1_vector_w"][3], 0, [6, 32]))]
bad = 0
for m, name, f in M:
    d = copy.deepcopy(dict(boxes=B, cones=C, upper=G)[m]); f(d); r = run(m, d); bad += r[0] == 0; print(("rejected" if r[0] else "ACCEPTED !!"), m, "-", name, "|", r[1])
print(f"{len(M)-bad}/{len(M)} corruptions rejected"); sys.exit(bad > 0)
