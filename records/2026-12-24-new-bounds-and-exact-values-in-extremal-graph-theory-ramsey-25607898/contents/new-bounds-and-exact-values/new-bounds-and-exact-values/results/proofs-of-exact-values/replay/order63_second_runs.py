#!/usr/bin/env python3
"""Second runs of the formulas behind the bounds for 63 vertices.   usage: order63_second_runs.py PROOFS_DIR
Girth 10: every one of the 105 + 724 refutations needs a ledger row written by another working session than the first solver's, with the verdict of cake_lpr and
the same formula (compared by SHA-256 of the formula or of the proof here where the ledger holds it, else the statement of the second program); the same for the 1018 cases of the last root.
Girth 8: the 2 root types of (30,33), the 8 of (30,30), the 37 formulas of (31,32) and the 148 of (29,29).  Last line: ALL FORMULAS HAVE A RECORDED SECOND RUN"""
import sys
if not __debug__: sys.exit("This checker relies on assert statements; run it without python -O.")
import csv, glob, gzip, json, os, re
D = os.path.abspath(sys.argv[1]); C = D + "/version3/girth10/research/campaign"; V = "s VERIFIED UNSAT"; bad = []
def say(name, need, two, own): print("%-44s %5d formulas, run twice %5d, hash compared here %5d" % (name, need, two, own)); (need == two) or bad.append(name)
def rows(f):
    t = open(f).read().splitlines(); return ("semi", [x.split(";") for x in t if x.strip()]) if ";" in t[0] else ("csv", list(csv.DictReader(t)))
# girth 10, splits (29,34), (30,33): logs of the second program
for m, n, k in ((29, 34, 5), (30, 33, 100)):
    j = json.load(open(C + "/g10-theory/order63/out/%d_%d_e91.json" % (m, n))); assert len(j["sat"]) == k and all(x["verdict"] == V for x in j["sat"])
    t = open(C + "/audit/g10-referee/widererun_%d_%d_log.txt" % (m, n)).read(); good = {int(c) for c in re.findall(r"(?m)^(\d+) UNSAT %s CNF equal" % V, t)} & {x["config"] for x in j["sat"]}; say("girth 10 (%d,%d)" % (m, n), k, len(good), 0)
j = json.load(open(C + "/g10-theory/order63/out/31_32_e91.json"))
S = j["sat"]; pos = {x["config"]: i for i, x in enumerate(S)}; assert len(pos) == len(S) == 720; two = set(); own = set()
# first solvers of these 720: g10-theory, g10-b (81 entries) and g10-c, none of which wrote a ledger below
for who, f in (("audit", "audit/g10-referee/second_31_32_odd.csv"), ("audit", "audit/g10-referee/second_31_32_tail.csv"), ("audit", "audit/g10-referee/second_31_32_530_719.csv"), ("g10-e", "g10-e/second_runs/31_32_at_91_entries.csv"), ("g10-a", "g10-a/lowdeg/second_31_32_even_below_448.csv"), ("g8-theory", "g8-theory/second_runs/g10_31_32_448_511.csv")):
    kind, T = rows(C + "/" + f)
    for r in T:
        if kind == "semi":
            i = int(r[0]); ok = int(r[1]) == S[i]["config"] and r[2] == "UNSAT" and r[3] == V and r[4] == S[i]["cnf_sha"]; own.add(i) if ok else None
        else:
            i = pos[int(r["config"])]; ok = int(r["after"]) == S[i]["after"] and r["hash_equal"] == "1" and r["verdict"] == V and r["rc"] == "20"
            if ok and not r.get("cnf_sha"): assert r["proof_sha"] == S[i]["proof_sha"]; own.add(i)
            if ok and r.get("cnf_sha"): assert r["cnf_sha"] == S[i]["cnf_sha"]; own.add(i)
        assert ok, (f, r); two.add(i)
say("girth 10 (31,32), first stage", 720, len(two), len(own))
two = set()
for f in ("second_31_32_stage2.csv", "second_208147_direct.csv"):
    for r in rows(C + "/audit/g10-referee/" + f)[1]: x = j["sat2"][int(r[0])]; assert int(r[1]) == x["config"] and r[3] == V and r[4] == x["cnf_sha"]; two.add(x["config"])
say("girth 10 (31,32), second stage", 4, len(two), len(two))
K = lambda x: json.dumps(x["choices"]); R = {K(x): x for x in json.load(open(C + "/g10-b/order63/split_208147.json"))["leaves"]}; assert len(R) == 1018; two = set(); own = set()
for who, f, l, _ in json.load(open(C + "/second_208147/index.json")):
    L = [json.loads(x) for x in open(C + "/g10-b/order63/" + l)]
    for t in open(C + "/second_208147/" + f).read().splitlines():
        if not t[:1].isdigit(): continue
        x = t.split(";" if ";" in t else ","); y = L[int(x[0])]
        ok = (x[1] == "UNSAT" and x[2] == V and x[3] == y["cnf_sha"]) if ";" in t else (x[1:5] == ["1", "20", "1", "1"] and x[6] == V)
        assert ok and y["first"] != who and R[K(y)]["cnf_sha"] == y["cnf_sha"], (f, t); two.add(K(y)); own.add(K(y)) if ";" in t else None
say("girth 10 (31,32), cases of the last root", 1018, len(two), len(own))
# girth 8
B = D + "/version3/girth8/research/campaign/g8-d/lp-referee/"
for m, n, e, k in ((30, 33, 113, 2), (30, 30, 106, 8)):
    P, = glob.glob(D + "/version3/girth8/pinned/exact-g8-theory@*/research/campaign/g8-theory/order63/lp%d%d/ad_%d_%d_%d.csv" % (m, n, m, n, e))
    need = {(r["side"], r["type"]) for r in csv.DictReader(open(P)) if r["verdict"] == V}; assert len(need) == k
    two = {(q[1], q[2]) for q in (re.match(r"0 (row|col) \d (.+) True True True " + V, l) for l in open(B + "resat_%d_%d_%d.txt" % (m, n, e))) if q}; say("girth 8 (%d,%d)" % (m, n), k, len(two & need), 0)
P = glob.glob(D + "/version3/girth8/pinned/exact-g8-theory@*/research/campaign/g8-theory/order63/lp3132/c4star_live_31_32_113_0.csv")[0]; F = {(r[0], r[1]): r for r in rows(P)[1] if r[6] == V}
L = glob.glob(D + "/version3/girth8/second_runs/exact-audit@*/research/campaign/audit/lp-referee/livererun_31_32_113_log.txt")[0]; two = set()
used = {(x[0], x[1]) for x in json.load(gzip.open(P[:-4] + ".json.gz", "rt"))["steps"] if x[2] == "R"}; assert len(used) == 37 and used <= set(F)
for l in open(L):
    q = re.match(r"(row|col) (.+) state (\d+) UNSAT CNF equal proof equal " + V, l)
    if q: assert F[q[1], q[2]][2] == q[3]; two.add((q[1], q[2]))
say("girth 8 (31,32)", 37, len(two & used), 0)
# girth 8, (29,29): formulas of the proof from the step lists, second runs from ledgers of a working session that did not solve them first
C8 = D + "/version3/girth8/pinned/exact-g10-c@e6f77fa938/research/campaign/g8-m26-29-lp/live_29_29/"; A8 = D + "/version3/girth8/pinned/exact-g10-a@8158b94921/research/campaign/g10-a/g8_29_29/subv/pair7/"
def led(pat):
    f, = glob.glob(D + "/version3/girth8/" + pat); return rows(f)[1]
def steps(f, k=None):
    j = json.load(gzip.open(f, "rt") if f.endswith("gz") else open(f)); s = j["steps"] if isinstance(j, dict) else j; return {(x[0], x[1]) for x in s[:k] if x[2] == "R"}
need = {}; hs = {}   # hash -> pair; second runs: hashes with an accepted proof
for p, f, k in ((0, C8 + "live_29_29_101_0", None), (1, C8 + "live_29_29_101_1", None), (3, C8 + "live_29_29_101_3", None), (4, C8 + "g10a/pair4/live_29_29_101_4", None), (7, A8 + "live_29_29_101_7", 52)):
    g = f + (".json.gz" if os.path.exists(f + ".json.gz") else ".json"); U = steps(g, k); T = {(r[0], r[1]): r for r in rows(f + ".csv")[1] if r[-2] == V}; assert U <= set(T), (p, U - set(T))
    for u in U: need[T[u][3]] = (p,) + u + (T[u][2],)
for t in ("334_344_344_4334", "344_344_344_4333"):
    T = rows(A8 + "subv_29_29_101_7_%s.csv" % t)[1]; assert len(T) == 13 and all(r[-2] == V for r in T)
    for r in T: need[r[1]] = (7, t, r[0], "")
assert len(need) == 148 and [sum(v[0] == p for v in need.values()) for p in (0, 1, 3, 4, 7)] == [2, 9, 3, 65, 69]
S8 = [("research/campaign/g8-d/lp-referee/second_29_29_101.csv", 4, (0,)), ("second_runs/exact-g8-c@*/research/campaign/g8-26-29-case/second_29_29/second_29_29_101_1.csv", 3, (1,)),
      ("second_runs/stoic-pasteur-l7fg7w@*/research/campaign/coordinator-checks/second_29_29/second_29_29_101_3.csv", 0, (3,)), ("pinned/exact-g8-b@*/research/campaign/g8-b/second_runs/second_29_29_101_4.csv", 3, (4,))]
c7 = "second_runs/exact-c4star@*/research/campaign/c4star/g8_29_29/second_run_BD/"
S8 += [(c7 + "second_29_29_101_7.csv", 3, (7,)), (c7 + "second_subv_29_29_101_7_334_344_344_4334.csv", 1, (7,)), (c7 + "second_subv_29_29_101_7_344_344_344_4333.csv", 1, (7,)),
       ("second_runs/exact-g10-a@*/research/campaign/g10-a/g8_29_29/subv/pair7/second_base.csv", 3, (7,)), ("second_runs/exact-g8-theory@*/research/campaign/g8-theory/second_runs/pair7_29_29/second_base_g8theory.csv", 3, (7,))]
two = set()
for f, c, ps in S8:
    for r in led(f):
        h = r[c]
        if V not in r or h not in need or need[h][0] not in ps: continue
        if "second_base.csv" in f and need[h][1:] == ("row", "3:3.3 4:3.3.3 4:3.3.3 4:3.3.4", "45"): continue   # g10-a solved this one first as well
        two.add(h)
say("girth 8 (29,29)", 148, len(two), len(two))
for h in set(need) - two: print("   no second run:", need[h], h)
assert not bad, bad
print("ALL FORMULAS HAVE A RECORDED SECOND RUN")
