#!/usr/bin/env python3
"""Stress file for Theorems D, E, F (paper Sections 2-5). Independent of the certifier and the C++ code.

Checks, each by an assertion:
  1. Lemma 3.1(1),(2): F_12 identities, H_6 factorization, resultant 2^20 3^72, J >= 1 on the reals,
     and the quadratic relation between F_12 and J (eq. 3.3).
  2. Theorem D: the certified bound gives z <= 5053 (exact big-integer comparison), the search reaches 5055,
     and the logged pair count equals sum_{z<=5055} floor((z^11-1)^(1/3)) recomputed here.
  3. Theorem E: every certified bound lies below its searched height, k >= 89 is excluded for z >= 2,
     every k in [7, 88] is covered by exactly the runs in the log, and the logged pair counts add up.
  4. Theorem F: |F_7(2^95)| = 358436 recomputed by an independent DFS; 310000^2 750000^3 > 2^95; the
     Theorem B(1) bound of [Pul26] is below 2^95.
  5. Known solutions in Corollaries D.1 and E.1 satisfy their equations and are primitive.
  6. Mutations: each check above fails when its input is perturbed.
Refuses python -O.
"""
import sys
if not __debug__:
    raise SystemExit("REFUSED: stress.py must not run under python -O")
import json, math, re
from fractions import Fraction
from pathlib import Path
import sympy as sp
import mpmath as mp

ROOT = Path(__file__).resolve().parents[1]          # extensions/
mp.mp.dps = 50
n_ok = 0
def ok(cond, msg):
    global n_ok
    assert cond, msg
    n_ok += 1

# ---------- 1. Lemma 3.1 identities ----------
v, X, J, b = sp.symbols("v X J beta")
N2 = (v**2 - v + 1)**6
Q5 = v*(v - 1)*(v + 1)*(v - 2)*(2*v - 1)
H6 = (v**2 - 4*v + 1)*(v**2 + 2*v - 2)*(2*v**2 - 2*v - 1)
ok(sp.expand(4*N2 - 27*Q5**2 - H6**2) == 0, "4N^2 - 27Q5^2 = H6^2")
res = sp.resultant(sp.expand(27*Q5**2), sp.expand(4*N2), v)
ok(res == 2**20 * 3**72, f"resultant {sp.factorint(res)}")
ok(sp.expand(4*(X + sp.Rational(3, 4))**3 - 27*(X - sp.Rational(1, 4))**2 - X*(2*X - sp.Rational(9, 2))**2) == 0,
   "J >= 1 identity")
Jv = 4*(v**2 - v + 1)**3 / (27*v**2*(v - 1)**2)
ok(sp.simplify(4*(Jv - 1)/Jv**2 - 27*Q5**2/(4*N2)) == 0, "F12 = 4(J-1)/J^2 = 27 Q5^2 / (4 N^2)")
ok(sp.expand(27*v**2*(v - 1)**2*(Jv - 1) - ((v + 1)*(v - 2)*(2*v - 1))**2).equals(0) or
   sp.simplify(27*v**2*(v - 1)**2*(Jv - 1) - ((v + 1)*(v - 2)*(2*v - 1))**2) == 0, "J - 1 square")
# F12 = 1/beta  <=>  beta J^2 - 4 beta ... : 4(J-1)/J^2 = 1/beta  <=>  J^2 - 4 beta J + 4 beta = 0
Jp = 2*b + 2*sp.sqrt(b*(b - 1))
ok(sp.simplify(4*(Jp - 1)/Jp**2 - 1/b) == 0, "J_+ solves F12 = 1/beta")
# eta^2 = 1 - F12 = 1 - B0/Binf = -A/Binf with A = B0 - Binf
ok(sp.simplify(((Jp - 2)/Jp)**2 - (1 - 1/b)) == 0, "eta^2 = 1 - 1/beta")
# p = 3 constant used in the proof: 1/(z+1) + 1/(z-2) + 2/(2z-1) = -sqrt(-3) at z = zeta_6
z6 = (1 + sp.sqrt(-3))/2
ok(sp.simplify(1/(z6 + 1) + 1/(z6 - 2) + 2/(2*z6 - 1) + sp.sqrt(-3)) == 0, "zeta_6 constant")
# p = 3, 3 | B0, long flag: Q5/(v+1) at v=-1 is 18, N(-1) = 27
ok((Q5/(v + 1)).subs(v, -1) == 18 and ((v**2 - v + 1)**3).subs(v, -1) == 27, "values at v = -1")
# real roots: F12 in [0,1] on a grid of rationals (sanity, exact)
for k in range(-40, 41):
    x = Fraction(k, 7)
    if x in (0, 1):
        continue
    Nx = (x*x - x + 1)**3
    Jx = 4*Nx / (27*x*x*(x - 1)**2)
    F = 4*(Jx - 1)/Jx**2
    assert Jx >= 1 and 0 <= F <= 1
n_ok += 1

# ---------- 2. Theorem D ----------
cert = json.loads((ROOT / "covers_ext/certified_ext.json").read_text())
t1 = cert["Target_1_k11"]
Hd = mp.mpf(t1["H_pos_bound"])
ok(Hd < mp.mpf("135.334"), "paper states 135.334")
def zmax(H, k):  # largest z with z^k < 2^H (H real), exact via comparison in high precision
    z = int(mp.floor(mp.power(2, H / k)))
    while mp.mpf(z + 1)**k < mp.power(2, H): z += 1
    while mp.mpf(z)**k >= mp.power(2, H): z -= 1
    return z
ok(zmax(Hd, 11) == 5053 == t1["z_pos_max"], "z <= 5053")
ok(zmax(mp.mpf(t1["H_sgn_bound"]), 11) == 5785, "signed z <= 5785")
ok(zmax(Hd, 11) <= 5055, "search reaches the bound")
def icbrt(n):
    r = int(round(n ** (1/3))) if n < 2**1000 else 0
    while r**3 > n: r -= 1
    while (r + 1)**3 <= n: r += 1
    return r
chunks = sorted((ROOT / "ext1_k11/logs").glob("chunk*.log"))
logged, ranges = 0, []
for c in chunks:
    m = re.search(r"z=\[(\d+),(\d+)\] eff_pairs=(\d+) .* sols=(\d+)", c.read_text())
    lo, hi, ep, sols = map(int, m.groups())
    ok(sols == 0, f"{c.name} sols")
    ok(ep == sum(icbrt(z**11 - 1) for z in range(lo, hi + 1)), f"{c.name} pair count")
    ranges.append((lo, hi)); logged += ep
ranges.sort()
ok(ranges[0][0] == 1 and ranges[-1][1] == 5055 and all(ranges[i][1] + 1 == ranges[i + 1][0] for i in range(len(ranges) - 1)),
   "chunks contiguous on [1, 5055]")
ok(logged == 41231177930753692, "total D pairs")
# mutation: a gap in the chunks is detected
mut = ranges[:2] + ranges[3:]
assert not all(mut[i][1] + 1 == mut[i + 1][0] for i in range(len(mut) - 1)); n_ok += 1
# mutation: a bound 1 bit higher would leave z unsearched
assert zmax(Hd + 1, 11) > 5055; n_ok += 1

# ---------- 3. Theorem E ----------
t2 = cert["Target_2_25k"]
reg = {"k_ge_11": (88.311, 89), "k_ge_9": (96.208, 97), "k_ge_7": (124.953, 125), "k_ge_6": (377.766, 378)}
for key, (stated, hint) in reg.items():
    Hb = t2[key]["H_bound"]
    ok(Hb < stated <= hint and t2[key]["H_int"] == hint, f"E {key}")
log = (ROOT / "ext2_25k/fc_25k_exact.log").read_text().strip().splitlines()
covered, pairs = {}, 0
for line in log:
    m = re.search(r"k=\[?(\d+)(?:,(\d+))?\]? H=(\d+) .*eff_pairs=(\d+) .*sols=(\d+)", line)
    klo, khi, H, ep, sols = m.groups()
    klo = int(klo); khi = int(khi) if khi else klo; H = int(H)
    ok(int(sols) == 0, "E sols")
    pairs += int(ep)
    for k in range(klo, khi + 1):
        covered[k] = max(covered.get(k, 0), H)
def need(k):
    return 88.311 if k >= 11 else 96.208 if k >= 9 else 124.953
ok(all(k in covered and covered[k] > need(k) for k in range(7, 89)), "every k in [7,88] searched past its bound")
ok(2**89 > 2**88.311, "k >= 89 excluded for z >= 2")
ok(pairs == 18978500577626, "E pair total")
# mutation: drop the k = 8 run
cov2 = {k: h for k, h in covered.items() if k != 8}
assert not all(k in cov2 and cov2[k] > need(k) for k in range(7, 89)); n_ok += 1

# ---------- 4. Theorem F ----------
cut = json.loads((ROOT.parent / "covers/certified_cutoffs.json").read_text())
ok(float(cut["Theorem_B"]["jk_ge_7"]["H_bound"]) < 94.95, "Pul26 Thm B(1) j_min=7 bound")
ok(310000**2 * 750000**3 > 2**95, "a0^2 b0^3 > 2^95")
LIM = 2**95
P = list(sp.primerange(2, int(round(LIM ** (1/7))) + 2))
cnt = 0
def dfs(i, n):
    global cnt
    cnt += 1
    for j in range(i, len(P)):
        p = P[j]
        q = n * p**7
        if q >= LIM:
            break
        while q < LIM:
            dfs(j + 1, q)
            q *= p
dfs(0, 1)
ok(cnt == 358436, f"|F_7(2^95)| = {cnt}")
ok("|F_7|=358436" in (ROOT / "ext4b_full_sums/full_2_7_7_H95.log").read_text(), "log |F_7|")
ok("unique_primitive=0" in (ROOT / "ext4b_full_sums/full_2_7_7_H95.log").read_text(), "F sols")


# ---------- 6. Mutations of the search code (k11_sieve.cpp) ----------
import shutil, subprocess, tempfile
assert shutil.which("clang++"), "clang++ is needed for the code mutation tests"
src = (ROOT / "ext1_k11/k11_sieve.cpp").read_text()
anchor = "if (zdiv && (y % bp) == 0) continue;"
assert src.count(anchor) == 1
def mutant(cond):
    return src.replace(anchor, f"if ((zdiv && (y % bp) == 0) || ({cond})) continue;")
variants = {"orig": src,
            "drop y=1 mod 29": mutant("p == 29 && y == 1"),
            "drop y=0 mod 5": mutant("p == 5 && y == 0"),
            "drop y=4 mod 5": mutant("p == 5 && y == 4")}
tmp = tempfile.mkdtemp()
bins = {}
for name, code in variants.items():
    f = Path(tmp) / (name.replace(" ", "_").replace("=", "") + ".cpp")
    f.write_text(code)
    subprocess.run(["clang++", "-std=c++17", "-O2", "-pthread", str(f), "-o", str(f.with_suffix(""))], check=True)
    bins[name] = str(f.with_suffix(""))
def scan(b, *a):
    out = subprocess.run([b, "scan", *map(str, a), "4"], capture_output=True, text=True, check=True).stdout
    return re.sub(r" time=[0-9.]+s", "", out.strip())
# expected line recorded from the unmutated program on 2026-12-16 (z in [1821,1823] uses the CRT level containing 29)
EXPECT = "mode=k11_pos z=[1821,1823] eff_pairs=2706859499277 crt_steps=508303928 exact=117078 sols=0"
ok(scan(bins["orig"], 11, 1821, 1823) == EXPECT, "unmutated sieve reproduces the recorded line")
for name in ("drop y=1 mod 29", "drop y=0 mod 5"):
    ok(scan(bins[name], 11, 1821, 1823) != EXPECT, f"mutation '{name}' detected by the recorded line")
# a dropped class containing a known solution is caught by the positive control (1414 = 4 mod 5)
ok(" sols=1" in scan(bins["orig"], 7, 65, 65), "control 65^7 found by unmutated sieve")
ok(" sols=0" in scan(bins["drop y=4 mod 5"], 7, 65, 65), "mutation dropping 1414 mod 5 loses the control")
shutil.rmtree(tmp, ignore_errors=True)

# ---------- 5. Known solutions ----------
from math import gcd
for (x, y, z, k) in [(2213459, 1414, 65, 7), (15312283, 9262, 113, 7), (13, 7, 2, 9)]:
    ok(x*x + y**3 == z**k and gcd(x, y) == gcd(y, z) == gcd(x, z) == 1, f"D.1 {x}")
ok(2**5 + 7**2 == 3**4 and 3**5 + 11**4 == 122**2, "E.1 solutions")
# mutation: a perturbed solution fails
assert 2213459**2 + 1414**3 != 65**7 + 1; n_ok += 1

print(f"[stress] ALL {n_ok} CHECKS PASSED")
