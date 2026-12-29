"""Stress tests: recompute the bounds at points from the definition, and corrupt the certificates. Needs numpy; the C++ part needs ./verify (made by verify_cpp.sh)."""
import glob, json, os, random, shutil, subprocess, sys, tempfile
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
import numpy as np
from core import CERT, QS, Exact
from cover_exact import AB, RS, pick
from number_field import verify_gram_bundle
rnd = random.Random(20261229); q = QS[5]; V = 7
def descend(h, g, F):                                       # gradient descent from x = 1 on a function of one variable
    x = Fr(1)
    for t in h: x -= t*g(x)
    return F(x)
def slacks(b, P, f, h, zero, half):
    """(2.1) from the definition: nodes z_i are coefficient vectors over b_0..b_6, gradients are unit vectors, inner products come from P."""
    Z = [[zero]*V]+[[b]+[-h[m] if m < k else zero for m in range(5)]+[zero] for k in range(6)]; gr = [[zero]*V]+[[b if a == i else zero for a in range(V)] for i in range(1, V)]
    def ip(x, y): return sum((x[a]*P[a][c]*y[c] for a in range(V) for c in range(V) if x[a] != zero and y[c] != zero), zero)
    out = []
    for i in range(V):
        for j in range(V):
            if i != j:
                d = [x-y for x, y in zip(Z[i], Z[j])]; e = [x-y for x, y in zip(gr[i], gr[j])]; out.append(f[i]-f[j]-ip(gr[j], d)-ip(e, e)*half)
    return out
if not os.path.exists("./verify"): sys.exit("run verify_cpp.sh first: this file needs ./verify")
# F, started first because it is the longest part: 40 stored boxes removed, both cover checks must reject (result below)
WF = tempfile.mkdtemp(); shutil.copytree("..", WF+"/p", ignore=shutil.ignore_patterns("paper", "logs", "__pycache__")); fn = WF+"/p/certificates/boxes_N5_05of12.json"; d = json.load(open(fn)); del d["boxes"][100:140]; json.dump(d, open(fn, "w"))
JPY = subprocess.Popen([sys.executable, "-B", "cover_exact.py", "5", "exact"], cwd=WF+"/p/verify", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
JCPP = subprocess.Popen(["./verify", "cover"]+sorted(glob.glob(WF+"/p/certificates/boxes_N5_*of12.json")), cwd=WF+"/p/verify", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
# A. closed forms
ex = Exact("N5"); nf, h, C, one, zero = ex.nf, ex.h, ex.C, ex.o, ex.z; R = nf.rat; r2 = h[0]
assert (r2*r2-R(2)).is_zero() and (h[1]-R(2)).is_zero() and (h[2]-r2).is_zero() and (h[3]*h[3]-R(7)-r2*4).is_zero() and (h[4]-R(Fr(3, 2))).is_zero() and r2.sign() > 0 and h[3].sign() > 0
S = sum(h, zero); prod = one
for x in h: prod = prod*(x-one)
assert (C*(R(2)+S*4)-one).is_zero() and (C*2-prod*prod).is_zero() and (C*(R(16)+r2*8+h[3]*4)-one).is_zero()
a = r2-one; al = a*a; be = Fr(1, 4)                         # joins: (sqrt2) has rate a = sqrt2 - 1; s-join of two copies; f-join with (3/2) of rate 1/4
# middle step mu solves (2 al be (mu-1) + al + be)^2 = al^2 + 6 al be + be^2 (s-join), (4 al be (mu-1) + al)^2 = al^2 + 8 al be (f-join)
assert ((a*a*2*(h[1]-one)+a*2)*(a*a*2*(h[1]-one)+a*2)-a*a*8).is_zero() and ((al*(h[3]-one)+al)*(al*(h[3]-one)+al)-al*al-al*2).is_zero()
assert (a*a*2-al*(a*2+a*a*2*(h[1]-one)+a*2)).is_zero() and (al*(Fr(1, 2))-C*2*(al+one+al*h[3])).is_zero()      # joined rates: al = a s-join a, and 2C
B4 = verify_gram_bundle(json.load(open(os.path.join(CERT, "obsf_exact_gram_certificates.json"))))
for key in ("N4_A", "N4_B"): N4, nf4, _, C4, *_ = B4[key]; assert N4 == 4 and (nf4.rat(QS[4])-C4).sign() > 0      # q_4 > C_4 (Corollary 2)
print("A. closed forms of h*, C, 2C = prod (h_m - 1)^2 and the joins hold in Q(theta); q_4 > C_4")
# B. one-dimensional test functions, run exactly
cnt = [0]*4; margin = None
for s in range(3000):
    M = rnd.choice([3, 8, 100, 4096]); signed = s % 2 == 0; hh = [Fr(rnd.randint(-M*1024 if signed else 0, M*1024), 1024) for _ in range(5)]
    H = np.array([[float(x) for x in hh]]); k, i = pick(H, H, float(q), signed=min(hh) < 0); k, i = int(k[0]), int(i[0])
    if k < 0: assert min(hh) >= 0; continue
    if k == 2: mu = 1/RS[i]; g = lambda x: mu*x; F = lambda x: mu*x*x/2
    else:
        if k == 0: A = 1/(1+2*sum(hh)); B = Fr(1)
        elif k == 1: A = 1/(1+sum(hh[:i], Fr(0))); B = A*(hh[i]-1)/(1+2*sum(hh[i+1:], Fr(0)))
        else: A, B = Fr(AB[i][0], 256), Fr(AB[i][1], 256)
        g = lambda x: min(max(x, -B), A); F = lambda x: A*x-A*A/2 if x > A else (-B*x-B*B/2 if x < -B else x*x/2)
    v = descend(hh, g, F); assert type(v) is Fr and v >= q; cnt[k] += 1; margin = v-q if margin is None else min(margin, v-q)
print(f"B. gradient descent run exactly on test functions at {sum(cnt)} schedules, half of them allowing negative steps: all values >= q* (Huber {cnt[0]}, overshoot {cnt[1]}, quadratic {cnt[2]}, two-threshold {cnt[3]}; smallest margin {float(margin):.1e})")
# C. Gram boxes at random points
low = None; n = 0
for fn in sorted(glob.glob(os.path.join(CERT, "boxes_N5_*of12.json"))):
    for c in rnd.sample(json.load(open(fn))["boxes"], 25):
        den, vd = c["den"], c["vden"]; it = iter(c["Q"]); Q = [[0]*6 for _ in range(6)]
        for r in range(6):
            for s in range(r, 6): Q[r][s] = Q[s][r] = Fr(next(it), den)
        U = [[Fr(int(a == k)) for k in range(6)] for a in range(6)]; U.insert(c["piv"], [Fr(-x, vd) for x in c["v"]])
        P = [[sum(U[a][k]*Q[k][l]*U[b][l] for k in range(6) for l in range(6)) for b in range(V)] for a in range(V)]
        for _ in range(3):
            hh = [Fr(x, 1024)+Fr(y-x, 1024)*Fr(rnd.choice([0, 16, rnd.randint(0, 16)]), 16) for x, y in zip(c["lo"], c["hi"])]; w = [hh[m]-Fr(c["lo"][m]+c["hi"][m], 2048) for m in range(5)]
            f = [Fr(0)]+[Fr(c["f"][i], den)+sum(Fr(c["G"][i][m], den)*w[m] for m in range(5)) for i in range(6)]
            assert P[0][0] == 1 and min(slacks(Fr(1), P, f, hh, Fr(0), Fr(1, 2))) >= 0 and f[6] >= q; n += 1; low = f[6]-q if low is None else min(low, f[6]-q)
print(f"C. {n} points in 300 Gram boxes: the 42 inequalities hold and the value is >= q* (smallest margin {float(low):.1e})")
# D. cones at random points, tau down to 1e-6
n = 0
for face in range(10):
    d = json.load(open(os.path.join(CERT, f"cones_N5_{face}.json"))); r = d["coord"]; o = [m for m in range(5) if m != r]
    for c in rnd.sample(d["cones"], 4):
        den = c["den"]; x = list(ex.part)
        for b, v in zip(c["beta"], ex.basis): x = [s+t*Fr(b, den) for s, t in zip(x, v)]
        P0 = ex.lift(ex.Q(x[5:], one)); P1 = ex.lift(ex.Q([R(Fr(t, den)) for t in c["Q1"]], one)); f0 = [zero]+x[:5]+[C]
        for tau in (Fr(1, 10**6), Fr(rnd.randint(1, 99), 100), Fr(1)):
            eta = [Fr(0)]*5
            for m in o: eta[m] = Fr(c["alpha"], 64)*Fr(rnd.randint(-8, 8), 8)
            hh = [h[m]+R(tau*Fr(5, 64)*(Fr(c["u"][m], 64)+eta[m])) for m in range(5)]; P = [[y*(1-tau)+z*tau for y, z in zip(s, t)] for s, t in zip(P0, P1)]
            f = [zero]+[f0[i]*(1-tau)+R(tau*(Fr(c["f1"][i-1], den)+sum(Fr(c["G"][i-1][k], den)*eta[m] for k, m in enumerate(o)))+tau*(1-tau)*Fr(c["phi"][i-1], den)) for i in range(1, V)]
            assert all(s.sign() >= 0 for s in slacks(one, P, f, hh, zero, Fr(1, 2))) and (f[6]-C).sign() > 0; n += 1
print(f"D. {n} points in 40 cones: the 42 inequalities hold and the value is > C, in exact arithmetic over Q(theta)")
# E. corrupted certificates
sys.stdout.flush(); subprocess.run([sys.executable, "-B", "mutate_py.py"], check=True)
if os.path.exists("./verify"):
    W = tempfile.mkdtemp(); subprocess.run([sys.executable, "-B", "mutate_cpp.py", W, "../certificates/boxes_N5_04of12.json", "../certificates/cones_N5_9.json"], check=True); shutil.rmtree(W)
else: sys.exit("run verify_cpp.sh first: the corruption tests of the C++ verifier need ./verify")
o1, o2 = JPY.communicate()[0], JCPP.communicate()[0]; assert JPY.returncode != 0 and "UNCOVERED" in o1 and JCPP.returncode != 0 and "uncovered box" in o2, (o1, o2); shutil.rmtree(WF)
print("F. 40 stored boxes removed: the Python and the C++ cover checks both reject")
print("stress: all checks passed")
