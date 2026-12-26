#!/usr/bin/env python3
"""Second runs of the formulas behind the girth-8 values new in version 3.   usage: g8_second_runs.py PROOFS_DIR
Reads the ledgers in version3/girth8/pinned and version3/girth8/second_runs.  A formula counts as run twice if two ledgers written by
different computations hold it with the same SHA-256 and the verdict "s VERIFIED UNSAT", or if the second ledger states for the same
root type that formula hash and proof hash agree with the first.  (26,36) needs no formula.  Last line: ALL FORMULAS HAVE A SECOND RUN"""
import sys
if not __debug__: sys.exit("This checker relies on assert statements; run it without python -O.")
import csv, glob, json, os
sys.dont_write_bytecode = True
R = os.path.join(os.path.abspath(sys.argv[1]), "version3", "girth8"); OK = "s VERIFIED UNSAT"; bad = []
def P(branch, f):
    g = glob.glob(os.path.join(glob.escape(R), "*", branch + "@*", "research", "campaign", f)); assert len(g) == 1, (branch, f, g); return g[0]
def rd(branch, f): return list(csv.DictReader(open(P(branch, f))))
def report(name, need, twice):
    print("%-58s %5d formulas, run twice %5d" % (name, need, twice)); (need == twice) or bad.append(name)
def table(files, key):                                                   # case -> formula hash -> set of ledgers
    W = {}
    for b, f in files:
        for r in rd(b, f):
            if r["verdict"] == OK and len(r["cnf_sha"]) == 64: W.setdefault((r[key[0]].removesuffix(",V"), r[key[1]]), {}).setdefault(r["cnf_sha"], set()).add(b)
    return W
two = lambda W, k: max((len(s) for s in W.get(k, {}).values()), default=0) >= 2
E, B, Z, A, D = "exact-g8-e", "exact-g8-b", "exact-zar", "exact-audit", "exact-g8-d"; L = "audit/lp-referee/"

# Method 9 (a): one formula per arrangement
C = table([(E, "g8-e/col4/run_26_29_C.csv"), (B, "g8-b/assembly/run_26_29_C_b.csv")], ("pair", "conf"))
report("(26,29), arrangements", 2272, sum(two(C, k) for k in C))
C = table([(E, "g8-e/col4/run_26_30_C.csv"), (E, "g8-e/col4/run_26_30_C2.csv"), (B, "g8-b/assembly/run_26_30_C_b.csv"), (Z, "g8-hard/coarse_26_30/run_26_30_C2_zar.csv"),
           ("stoic-pasteur-l7fg7w", "coordinator-checks/coarse_26_30/coord_C_26_30.csv")], ("pair", "conf"))
for p, n in (("5x2,4x14,3x10@6", 5335), ("5x1,4x16,3x9@6", 1242), ("4x18,3x8@6", 172)):
    report("(26,30), arrangements, rows " + p[:-2], n, sum(two(C, k) for k in C if k[0] == p))

# Method 9 (b): one column of size 2; the list of cases comes from the programs of the proof
H = os.path.dirname(P(E, "g8-e/col4/confU.py")); sys.path.insert(0, H); os.environ.setdefault("WORK", "/tmp")
sys.argv = ["runU.py", "none", "1", "1", "26,8,92,3,1"]                    # runU.py reads the cell from the command line
import confU, runU, runV, runW
key = ("cell", "case"); cell = "26,8,92,3,1"
U = table([(B, "g8-b/assembly/run_U_26_29_b.csv"), (E, "g8-e/col4/run_U_26_29.csv"), (Z, "g8-hard/coarse_26_29/run_U_26_29_zar.csv"), (D, "g8-d/second_U_26_29.csv"),
           ("exact-c4star", "c4star/coarse_26_29/run_U_26_29_c4star.csv"), ("stoic-pasteur-l7fg7w", "coordinator-checks/coarse_26_29/coord_U_26_29.csv")], key)
O = [("stoic-pasteur-l7fg7w", "coordinator-checks/coarse_26_29/coord_%s.csv")]
V, W = (table([(E, "g8-e/col4/run_%s_26_29.csv" % x)] + [(b, f % x) for b, f in O], key) for x in "VW")
name = lambda X, c: (cell, c) if (cell, c) in X else None              # one ledger writes the cell of route V with ",V"
allU = confU.cases(26, 8, mark=True, smin=0); N = [runU.name(c) for c in allU if 2 not in c[2]]; slow = set(runV.pats()); assert (len(allU), len(N), len(slow)) == (21897, 4941, 14)
pat = lambda c: c.split(" |")[0]; Uk = {k[1]: k for k in U if k[0].startswith(cell)}; main = [c for c in N if pat(c) not in slow]
report("(26,29), one column of size 2, root of largest fan", len(main), sum(c in Uk and two(U, Uk[c]) for c in main))
CV = {}; CW = {}
for c in runV.allcases():
    if not runV.void(c): CV.setdefault(pat(runV.name(c)), []).append(runV.name(c))
for c in runW.allcases(): CW.setdefault(pat(runW.name(c)), []).append(runW.name(c))
tot = 0
for p in sorted(slow):
    ways = {"largest score": (CV.get(p, []), V), "every root of score at least 5": (CW.get(p, []), W), "root of largest fan": ([c for c in N if pat(c) == p], U)}
    full = [(len(c), w) for w, (c, X) in ways.items() if all(name(X, x) and two(X, name(X, x)) for x in c)]
    print("   pattern %-28s complete with two runs: %s" % (p, "; ".join("%s (%d)" % (w, n) for n, w in full) or "NONE")); full or bad.append(p)
    tot += min(full)[0] if full else 0
assert not bad, "patterns without a complete route with two runs: %s" % bad
print("   the 14 patterns have a complete route with two runs, %d formulas; together with the cases above %d" % (tot, tot + len(main)))
assert tot + len(main) == 4996

# root types of Methods 7 and 8
def typed(name, need, first, second):
    """need: root types; first: root type -> formula hash, proof hash; second: set of root types whose repeat had equal hashes"""
    report(name, len(need), sum(k in first and k in second for k in need))
T = lambda r: (int(r["pair"]), r["side"], int(r["D"]), r["type"])
need = {tuple(x) for x in json.load(open(P(A, L + "used_all_29_32_108.json")))}; F = {T(r): r for r in rd(Z, "g8-hard/ad_29_32_108.csv") if r["verdict"] == OK}
S = {(int(r[0]), r[1], int(r[2]), r[3]) for f in (P(Z, "g8-hard/rerun_29_32_108.csv"), P("exact-c4star", "c4star/g8_29_32/rerun_zar_rows.csv")) for r in csv.reader(open(f)) if r[4:7] == ["True", "True", OK]}
typed("(29,32), root types", need, F, S)
need = {tuple(x) for x in json.load(open(P(A, L + "used_all_26_30_96.json")))}; F = {T(r): r for r in rd(B, "g8-b/assembly/26_30/ad_26_30_96.csv") if r["verdict"] == OK}
S = set()
for l in open(P(D, "g8-d/lp-referee/resat_26_30_96.txt")):
    if OK in l: w = l.split(OK)[0].split(); assert w[-3:] == ["True"] * 3; S.add((int(w[0]), w[1], int(w[2]), " ".join(w[3:-3])))
typed("(26,30), root types", need, F, S)
F = {(int(r["pair"]), r["side"], int(r["D"]), r["type"]): r for r in rd(B, "g8-b/assembly/26_29/ad_26_29_94.csv") if r["verdict"] == OK}
X = rd("exact-g10-c", "g8-m26-29-lp/second_runs/second_26_29_94.csv"); S = {T(r): r for r in X if r["verdict"] == OK and r["cnf_equal"] == r["proof_equal"] == "yes"}
report("(26,29), root types", 11, sum(k in F and F[k]["cnf_sha"] == r["cnf_sha"] for k, r in S.items()))
n = m = 0
for x in ("0_0", "1_1", "4_0"):
    a, b = ({r[1]: r for r in csv.reader(open(P(q, d + "maxsat_27_27_92_%s.csv" % x)), delimiter=";") if r[4] == OK} for q, d in ((A, L), ("stoic-pasteur-l7fg7w", "coordinator-checks/g8_27_27/")))
    n += len(a); m += sum(h in b and a[h][2] == b[h][2] for h in a)
report("(27,27), root types", n, m); assert n == 33
print("   (25,34): one formula, solved again with equal hashes (g8-d/lp-referee/REPORT_OUTER.md) and once more with another encoder:")
Y = [l.strip() for l in open(P(A, L + "types_25_34_103.csv")) if OK in l]; report("(25,34), root type, other encoder", 1, len(Y))
assert not bad, "without a second run: %s" % bad
print("ALL FORMULAS HAVE A SECOND RUN")
