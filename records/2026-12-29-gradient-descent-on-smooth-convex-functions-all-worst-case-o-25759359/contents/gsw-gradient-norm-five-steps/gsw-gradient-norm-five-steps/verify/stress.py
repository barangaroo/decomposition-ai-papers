"""Try to break the result. Run after verify_cpp.sh (it uses the compiled programs). Every line is printed only after its assertions hold.
A closed forms, one step by hand, boundary numbers; B random schedules and random points of stored boxes and cones; C corrupted data; D missing boxes."""
import glob, json, os, random, re, shutil, subprocess, sys, tempfile
if not __debug__: sys.exit("refusing to run under python -O")
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); getcontext().prec = 40
W = tempfile.mkdtemp(); R = os.path.join(W, "p"); shutil.copytree("..", R, ignore=shutil.ignore_patterns("paper", "logs", "__pycache__"))
rnd = random.Random(5); left = 40; fs = sorted(glob.glob(R+"/data/certificates/boxes_N4_*.json")); assert len(fs) == 4
for f in fs:
    d = json.load(open(f)); keep = set(rnd.sample(range(len(d["boxes"])), len(d["boxes"])-10)); left -= len(d["boxes"])-len(keep); d["boxes"] = [b for i, b in enumerate(d["boxes"]) if i in keep]; json.dump(d, open(f, "w"))
assert left == 0
def go(a, cwd=HERE): p = subprocess.run(a, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); return p.returncode, p.stdout
py = lambda *a: [sys.executable, "-B", *a]; Ns = ("5", "4", "3", "2")
jobs = [py("mutate.py", n) for n in Ns]+[py("pointwise.py", "replay", n, "400") for n in Ns]+[py("pointwise.py", "oned", n, "1500") for n in Ns]
with ThreadPoolExecutor(4) as ex: D1 = ex.submit(go, py("cover.py", "4", "exact"), R+"/verify"); D2 = ex.submit(go, ["./verify4", "cover", "../data/fields.json"]+[x.replace(R, "..") for x in fs], R+"/verify"); res = [ex.submit(go, j) for j in jobs]
# A. decimals of Section 2 recomputed from the closed forms with 40 digits; q_N > D_N; Lemma 5; N = 1
s = lambda x: Decimal(x).sqrt(); r2 = s(2); a = r2-1; b = 1+(-(a+1)+s((a+1)**2+4*a))/(2*a); al = 1/(1+r2+b); c = 1+(-al+s(al*al+2*al))/al; h = Decimal(3)/2
H = {1: [h], 2: [(3+s(9+8*r2))/4, r2], 3: [h, 1+r2, r2], 4: [h, c, r2, b], 5: [h, s(7+4*r2), r2, Decimal(2), r2]}; DN = {n: 1/(1+2*sum(v)) for n, v in H.items()}
assert ["%.10f" % DN[n] for n in range(1, 6)] == ["0.2500000000", "0.1318919529", "0.0857864376", "0.0623395579", "0.0481413843"] and ["%.6f" % x for x in (b, c)] == ["1.601232", "3.005144"]
q = {2: 1318928, 3: 857872, 4: 623404, 5: 481422}; assert all(0 < Decimal(q[n])/10**7-DN[n] < Decimal("1e-6") for n in q)
for n, h1 in H.items():                                              # the value at h* is also reached by phi = x^2/2 (balance of quadratic and Huber function)
    p = Decimal(1)
    for t in h1: p *= (1-t)**2
    assert abs(p-DN[n]) < Decimal("1e-35")
lng = lambda n: min((4096/Fr(5, 3)**k-1)**2/4**(2*(n-1))/Fr(5, 3)**k for k in range(n+1)); assert lng(5) > Fr(119, 1000) and lng(2) > 48000 and all(lng(n) > Fr(q[n], 10**7) for n in q)
def one(f0, f1, A, B, C): t = Fr(3, 2); d = A-2*B+C; return f0/4-C/2-((f0-f1-t*B-d/2)/2+(f1-f0+t*A-d/2)/4+(f1-C/2)/4)          # A, B, C = |g0|^2, <g0,g1>, |g1|^2
assert all(one(*[Fr(int(i == k)) for i in range(5)]) == 0 for k in range(5))
print("A. closed forms, decimals, q_N > D_N, prod (1-h_m)^2 = D_N at h*, long-step numbers and the one-step identity hold")
for j, f in zip(jobs, res):
    code, out = f.result(); print(out, end=""); assert code == 0, j
T = [re.search(r": (\d+)/(\d+) corruptions", f.result()[1]) for f in res[:4]]; assert all(m[1] == m[2] for m in T) and [int(m[1]) for m in T] == [38, 38, 38, 22]
print("B, C. random points and corrupted data: all parts passed; 136 corruptions rejected by both programs")
for (code, out), word in ((D1.result(), "open boxes"), (D2.result(), "uncovered box")): assert code != 0 and word in out, out[-300:]
shutil.rmtree(W); print("D. 40 stored boxes of the four-step case removed: the Python and the C++ cover checks both reject"); print("stress: all checks passed")
