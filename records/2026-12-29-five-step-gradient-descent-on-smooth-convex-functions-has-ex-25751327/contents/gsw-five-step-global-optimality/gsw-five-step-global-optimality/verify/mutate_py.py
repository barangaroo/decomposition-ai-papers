"""The first program must reject corrupted certificates too. Calls its acceptance functions directly on stored data."""
import copy, json, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
from core import QS, Exact, check_json, exact_check
def box(c):
    if len(c["Q"]) != 21: return False
    Q = [[0]*6 for _ in range(6)]; it = iter(c["Q"])
    for r in range(6):
        for s in range(r, 6): Q[r][s] = Q[s][r] = next(it)
    return exact_check(5, c["lo"], c["hi"], QS[5], c["piv"], c["vden"], c["v"], c["den"], Q, c["f"], c["G"])
B = json.load(open("../certificates/boxes_N5_04of12.json"))["boxes"]; n = sum(box(c) for c in B[:1000])
assert n == 1000; print("1000 stored boxes accepted"); bad = tot = 0
def st(o, k, v): o[k] = v
I = [1 if r == s else 0 for r in range(6) for s in range(r, 6)]
M = [("vden 0 forgery", lambda c: c.update(lo=[1000, 1600, 1000, 3200, 1100], hi=[2024, 2624, 2024, 4224, 2124], piv=1, vden=0, v=[0]*6, den=1, Q=I, f=[5]*6, G=[[0]*5]*6)),
     ("vden negative", lambda c: st(c, "vden", -c["vden"])), ("den 0", lambda c: st(c, "den", 0)), ("float entry", lambda c: st(c["f"], 2, float(c["f"][2]))), ("short f", lambda c: c["f"].pop()), ("short G row", lambda c: c["G"][2].pop()),
     ("value", lambda c: st(c["f"], 5, c["f"][5]-c["den"]//50)), ("Q00", lambda c: st(c["Q"], 0, c["Q"][0]+1)), ("Q diagonal", lambda c: st(c["Q"], 6, -1)), ("box enlarged", lambda c: st(c["hi"], 3, c["hi"][3]+1024)),
     ("kernel vector", lambda c: st(c["v"], 2, c["v"][2]+c["vden"]//2)), ("slope", lambda c: st(c["G"][5], 0, 9*c["den"])), ("empty box", lambda c: st(c["hi"], 0, c["lo"][0]))]
for i in (7, 500, 900):
    for name, f in M: c = copy.deepcopy(B[i]); f(c); ok = box(c); tot += 1; bad += ok; ok and print("ACCEPTED !!", i, name)
ex = Exact("N5"); d = json.load(open("../certificates/cones_N5_9.json")); r = d["coord"]
def cone(c): return check_json(ex, r, [Fr(a, 64) for a in c["u"]], Fr(c["alpha"], 64), Fr(5, 64), c)
M = [("value", lambda c: st(c["f1"], 5, c["f1"][5]-c["den"]//50)), ("beta", lambda c: st(c["beta"], 0, c["beta"][0]+c["den"])), ("Q1", lambda c: st(c["Q1"], 5, -1)), ("phi", lambda c: st(c["phi"], 0, c["phi"][0]+c["den"])),
     ("slope", lambda c: st(c["G"][5], 0, 9*c["den"])), ("alpha", lambda c: st(c, "alpha", 2*c["alpha"]))]
for i in (0, 3, 11):
    assert cone(d["cones"][i]) is None
    for name, f in M: c = copy.deepcopy(d["cones"][i]); f(c); ok = cone(c) is None; tot += 1; bad += ok; ok and print("ACCEPTED !!", i, name)
print(f"{tot-bad}/{tot} corruptions rejected by program 1"); sys.exit(bad > 0)
