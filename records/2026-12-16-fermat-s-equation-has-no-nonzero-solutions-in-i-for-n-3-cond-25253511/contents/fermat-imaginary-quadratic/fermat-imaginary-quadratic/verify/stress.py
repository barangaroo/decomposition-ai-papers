#!/usr/bin/env python3
"""Stress file (tries to break the result). Run after run_searches.sh. Every check asserts.

1. Independent recounts at the full bounds of Proposition 4 with code that shares nothing with
   nf_power_search.cpp: beal_indep.py (Z[i], Z[sqrt(-2)], Z[tau], exponents >= 6) and catalan_indep.py
   (exponents >= 5). Their power counts must equal the main program's (logs/searches.log), and they must
   find no primitive relation. For Z[omega], logs/indep_q3.log (indep_q3.c) must agree likewise, and both
   Z[omega] programs are rerun here at the reduced bound 2^90 and compared.
2. Positive controls: with exponents >= 2 relations exist and are found; the catalan-mode relation count of
   nf_power_search equals catalan_indep.control_count at small height in all three rings.
3. Mutations, each of which must be detected:
   M1 drop one unit twist in the beal search            -> crosscheck_qi.py fails
   M2 drop one unit twist in the catalan search         -> catalan control count differs
   M3 lower one searched bound in a copy of the log     -> local_nf.py fails
   M4 enlarge the different exponent at (1+i) by 1/2    -> local_nf.py fails (search no longer covers it)
   M5 perturb Phi in a copy of certified_nf.json        -> verify_nf.py fails
   M6 drop the Euclidean gcd check in beal_indep (count primitive = all hits) -> control count changes
4. python -O refusal of every Python program.
About 2 minutes. Refuses python -O."""
import sys
if not __debug__:
    raise SystemExit("REFUSED: stress.py must not run under python -O")
import os, re, shutil, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, "..", "logs")
sys.path.insert(0, HERE)
import beal_indep, catalan_indep
passed = 0
def ok(msg):
    global passed
    passed += 1
    print(f"[stress] ok {passed:2d}: {msg}", flush=True)

def parse_log(path):
    rows = {}
    for line in open(path):
        if line.startswith("mode="):
            kv = dict(t.split("=", 1) for t in line.split() if "=" in t)
            rows[(kv["mode"], kv["ring"])] = kv
    return rows
LOG = parse_log(os.path.join(LOGS, "searches.log"))
UNITS = {"qi": 4, "q2": 2, "q7": 2, "q3": 6}
BOUND = {("beal", "qi"): 62, ("beal", "q2"): 69, ("beal", "q7"): 67, ("beal", "q3"): 115,
         ("catalan", "qi"): 91, ("catalan", "q2"): 101, ("catalan", "q7"): 106}

# 1. bounds searched, zero hits, independent recounts ------------------------------------------------
for key, H in BOUND.items():
    r = LOG[key]
    assert int(r["H_N"]) == H, key
    assert r.get("nonunit_hits", "0") == "0" and r.get("nonunit_catalan_hits", "0") == "0" and r.get("catalan_hits", "0") == "0", key
    if key[1] != "q3":
        assert r.get("unit_hits", "0") == "0", key
ok("main searches reach every bound of Proposition 4 with no relation among non-units")

for ring in ("qi", "q2", "q7"):
    prim, ntw = beal_indep.run(ring, BOUND[("beal", ring)], 6)
    assert prim == 0
    assert ntw == (int(LOG[("beal", ring)]["powers"]) - 1) * UNITS[ring], (ring, ntw)
    ok(f"beal_indep {ring} H={BOUND[('beal', ring)]}: 0 primitive, power count matches main program")
    ntw, ncls, hits = catalan_indep.run(ring, BOUND[("catalan", ring)], 5)
    assert hits == []
    assert ncls == int(LOG[("catalan", ring)]["powers"]) - 1 and ntw == ncls * UNITS[ring], (ring, ncls)
    ok(f"catalan_indep {ring} H={BOUND[('catalan', ring)]}: 0 relations, power count matches main program")

q3 = open(os.path.join(LOGS, "indep_q3.log")).read()
m = re.search(r"indep_q3 H=115 kmin=6 bases=\d+ canonical_powers=(\d+) ordered_pairs=\d+ hits=\d+ primitive=(\d+)", q3)
assert m and m.group(2) == "0", q3[-300:]
assert int(m.group(1)) == int(LOG[("beal", "q3")]["powers"]) - 1
ok("indep_q3 Z[omega] H=115: 0 primitive relations, power count matches main program")

# rerun both Z[omega] searches at a reduced bound (the full run is in run_searches.sh) and compare counts
tq = tempfile.mkdtemp()
subprocess.run(["cc", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread", os.path.join(HERE, "indep_q3.c"), "-o", os.path.join(tq, "iq")], check=True)
subprocess.run(["clang++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", "-pthread", os.path.join(HERE, "nf_power_search.cpp"), "-o", os.path.join(tq, "nf")], check=True)
oi = subprocess.run([os.path.join(tq, "iq"), "90", "6", "8"], capture_output=True, text=True).stdout
on = subprocess.run([os.path.join(tq, "nf"), "beal", "q3", "6", "90", "8"], capture_output=True, text=True, check=True).stdout
mi = re.search(r"canonical_powers=(\d+) ordered_pairs=(\d+) hits=\d+ primitive=(\d+)", oi)
mn = re.search(r"powers=(\d+) pairs=(\d+) unit_hits=\d+ catalan_hits=(\d+) nonunit_hits=(\d+)", on)
assert mi and mn and mi.group(3) == "0" and mn.group(3) == "0" and mn.group(4) == "0"
assert int(mi.group(1)) == int(mn.group(1)) - 1 and int(mn.group(2)) - int(mi.group(2)) == int(mn.group(1)), (mi.groups(), mn.groups())
ok("indep_q3 and the main program rerun at H=90 in Z[omega]: 0 primitive, power and pair counts agree")

# 2. positive controls ------------------------------------------------------------------------------
assert beal_indep.run("qi", 12, 2)[0] > 0
ok("beal_indep finds primitive sums of squares (control)")
tmp = tempfile.mkdtemp()
def build(src_text, name):
    p = os.path.join(tmp, name + ".cpp"); open(p, "w").write(src_text)
    exe = os.path.join(tmp, name)
    subprocess.run(["clang++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror", "-pthread", p, "-o", exe], check=True)
    return exe
SRC = open(os.path.join(HERE, "nf_power_search.cpp")).read()
orig = build(SRC, "orig")
def cat_hits(exe, ring, H, k):
    out = subprocess.run([exe, "catalan", ring, str(k), str(H)], capture_output=True, text=True, check=True).stdout
    return out.count("HIT[")
for ring in ("qi", "q2", "q7"):
    a, b = cat_hits(orig, ring, 14, 2), catalan_indep.control_count(ring, 14, 2)
    assert a == b and a > 0, (ring, a, b)
    ok(f"catalan mode control {ring} H=14 k>=2: {a} relations, equal to the independent count")

# 3. mutations ------------------------------------------------------------------------------------
lines = SRC.split("\n")
beal_line = [i for i, l in enumerate(lines) if "for (int u = 0; u < U_CNT; ++u)" in l]
assert len(beal_line) == 2, beal_line
def mutant(idx):
    L = list(lines); L[idx] = L[idx].replace("u < U_CNT", "u < U_CNT - 1"); return "\n".join(L)
# M1: beal unit twist -> crosscheck fails
d1 = tempfile.mkdtemp()
shutil.copy(os.path.join(HERE, "crosscheck_qi.py"), d1)
open(os.path.join(d1, "m.cpp"), "w").write(mutant(beal_line[0]))
subprocess.run(["clang++", "-std=c++17", "-O2", "-pthread", os.path.join(d1, "m.cpp"), "-o", os.path.join(d1, "nf_power_search")], check=True)
r = subprocess.run([sys.executable, "crosscheck_qi.py", "--no-opt-test"], cwd=d1, capture_output=True, text=True)
assert r.returncode != 0
ok("M1 (beal search drops a unit twist) is detected by crosscheck_qi.py")
# M2: catalan unit twist -> control count differs
m2 = build(mutant(beal_line[1]), "m2")
assert any(cat_hits(m2, ring, 14, 2) != catalan_indep.control_count(ring, 14, 2) for ring in ("qi", "q2", "q7"))
ok("M2 (catalan search drops a unit twist) is detected by the control count")
# M3, M4: local_nf
def run_local(logpath=None, patch=None):
    d = tempfile.mkdtemp(); os.makedirs(os.path.join(d, "verify")); os.makedirs(os.path.join(d, "logs"))
    for f in ("local_nf.py", "certified_nf.json", "exactlib.py"):
        shutil.copy(os.path.join(HERE, f), os.path.join(d, "verify"))
    shutil.copy(logpath or os.path.join(LOGS, "searches.log"), os.path.join(d, "logs", "searches.log"))
    if patch:
        p = os.path.join(d, "verify", "local_nf.py"); s = open(p).read()
        assert patch[0] in s; open(p, "w").write(s.replace(patch[0], patch[1]))
    return subprocess.run([sys.executable, "local_nf.py"], cwd=os.path.join(d, "verify"), capture_output=True, text=True)
r = run_local()
assert r.returncode == 0 and "ALL INDEPENDENT CUTOFFS COVERED BY THE SEARCHES" in r.stdout, r.stdout[-500:] + r.stderr[-500:]
ok("local_nf.py passes on the real logs (control)")
bad = os.path.join(tmp, "searches_bad.log")
open(bad, "w").write(open(os.path.join(LOGS, "searches.log")).read().replace("ring=qi k>=6 H_N=62", "ring=qi k>=6 H_N=61"))
assert run_local(bad).returncode != 0
ok("M3 (searched bound for Z[i] lowered to 2^61) is detected by local_nf.py")
assert run_local(patch=('"Q(i)":        {2: [(2, Fr(1), 2)]', '"Q(i)":        {2: [(2, Fr(3, 2), 2)]')).returncode != 0
ok("M4 (different exponent at 1+i raised from 1 to 3/2) is detected by local_nf.py")
# M5: verify_nf with perturbed Phi
d5 = tempfile.mkdtemp()
for f in ("verify_nf.py", "exactlib.py"):
    shutil.copy(os.path.join(HERE, f), d5)
import json
J = json.load(open(os.path.join(HERE, "certified_nf.json")))
J["Step1_Exact_Quad_Cutoffs"]["Qi_m6_Beal_FLT"]["Phi_hi"] -= 0.01
json.dump(J, open(os.path.join(d5, "certified_nf.json"), "w"))
assert subprocess.run([sys.executable, "verify_nf.py"], cwd=d5, capture_output=True, text=True).returncode != 0
ok("M5 (Phi perturbed by 0.01 in certified_nf.json) is detected by verify_nf.py")
# M6: beal_indep without the gcd test counts non-primitive hits as primitive
src = open(os.path.join(HERE, "beal_indep.py")).read()
assert "if norm(gcd(X, Y)) == 1:" in src
d6 = tempfile.mkdtemp(); open(os.path.join(d6, "b.py"), "w").write(src.replace("if norm(gcd(X, Y)) == 1:", "if True:"))
r = subprocess.run([sys.executable, "b.py", "qi", "40"], cwd=d6, capture_output=True, text=True)
assert r.returncode != 0
ok("M6 (gcd test removed from beal_indep.py) makes it report non-primitive sums as solutions")

# 4. python -O refusal ----------------------------------------------------------------------------
for f in ("certify_nf.py", "verify_nf.py", "local_nf.py", "beal_indep.py", "catalan_indep.py", "crosscheck_qi.py", "stress.py"):
    r = subprocess.run([sys.executable, "-O", f, "qi", "12"], cwd=HERE, capture_output=True, text=True)
    assert r.returncode != 0, f
ok("every Python program refuses python -O")
print(f"[stress] ALL {passed} STRESS CHECKS PASSED (6 of 6 mutations detected)")
