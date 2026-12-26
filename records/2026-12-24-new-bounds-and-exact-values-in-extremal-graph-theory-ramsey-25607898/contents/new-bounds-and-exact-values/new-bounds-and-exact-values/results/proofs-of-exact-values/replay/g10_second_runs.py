#!/usr/bin/env python3
"""Second runs of the girth-10 refutations that are new in version 3 (and of the auxiliary bound ex(26,26) <= 71).
For every refuted configuration, and for every case of the one case split in (27,28), the records in version3/girth10 must hold a
second run with verdict "s VERIFIED UNSAT" on the same formula.  usage: g10_second_runs.py PROOFS_DIR
Rows of type A (side, config, after, hash_equal, ...) and of the case files carry the comparison of the formula hash made by the run
itself; the other rows carry the formula hash, which is compared here.  Proof hashes are compared where a row has one.
Last line: ALL REFUTATIONS HAVE A SECOND RUN"""
import sys
if not __debug__: sys.exit("This checker relies on assert statements; run it without python -O.")
import csv, json, os
R = os.path.join(os.path.abspath(sys.argv[1]), "version3", "girth10", "research", "campaign"); V = "s VERIFIED UNSAT"
P = lambda f: os.path.join(R, f); rec = lambda c: json.load(open(P("g10-theory/cells/%s.json" % c)))["sat"]
key = lambda ch: tuple(map(tuple, ch)); bad = []

def roots(name, sat, ledgers):
    """ledgers in the format of reprove.py: side, config, after, hash_equal, rc, verdict, ok, proof_sha"""
    S = {(q["side"], q["config"]): q for q in sat if "leaves" not in q}; got = {}
    for f in ledgers:
        for r in csv.DictReader(open(P(f))):
            q = S.get((int(r["side"]), int(r["config"])))
            if q and int(r["after"]) == q["after"] and (r["hash_equal"], r["ok"], r["rc"], r["verdict"]) == ("1", "1", "20", V):
                k = (q["side"], q["config"]); got[k] = got.get(k, False) or r["proof_sha"] == q["proof_sha"]
    return report(name, len(S), len(got), sum(got.values()), set(S) - set(got))

def report(name, n, second, same, miss):
    print("%-44s %5d refutations, second run %5d, of these with equal proof hash %5d" % (name, n, second, same), flush=True)
    if miss: bad.append(name); print("   missing:", sorted(miss)[:10])
    return n

six = [l.split() for l in open(P("g10-b/theory/26_26_second_proof_six.log")) if "VERIFIED UNSAT" in l]; sat = rec("26_26")
assert all("cnf hash equal True proof hash equal True" in " ".join(l) for l in six)
S6 = {int(l[0]): int(l[2]) for l in six}; hit = [q for q in sat if S6.get(q["config"]) == q["after"]]
ks = {(q["side"], q["config"]) for q in hit}; assert len(six) == 6 == len(ks), (len(six), len(ks))
roots("(26,26), %d of 1786" % (len(sat) - 6), [q for q in sat if (q["side"], q["config"]) not in ks], ["g10-theory/reproofs/26_26.csv"])
report("(26,26), the other six", 6, 6, 6, set())
L = "g8-theory/second_runs/"
roots("(26,29)", rec("26_29"), [L + "g10_26_29_LOG_front.csv", L + "g10_26_29_LOG_back.csv"])
roots("(27,30)", rec("27_30"), ["g10-theory/reproofs/27_30_second_run.csv"])
roots("(29,30)", rec("29_30"), ["g10-e/second_runs/29_30_at_84.csv"])

led = [l.split() for l in open(P("audit/g10-referee/ledgers_27_28.txt")) if l.strip() and l[0] != "#"]
strip = lambda p: p.split("research/campaign/")[1]; sat = rec("27_28")
split = [q for q in sat if "leaves" in q]; assert len(split) == 1; split = split[0]
roots("(27,28), configurations refuted by one formula", sat, [strip(x[2]) for x in led if len(x) == 3 and "38002" not in x[2]])
leaf = {key(x["choices"]): x for x in split["leaves"]}; got = {}
def add(ch, same): got[ch] = got.get(ch, False) or same
for x in led:
    f = strip(x[2])
    if "38002" not in f and len(x) == 3: continue
    if x[0] == "audit":                                             # position; status; verdict; formula hash; proof hash
        for r in csv.reader(open(P(f)), delimiter=";"):
            q = split["leaves"][int(r[0])]
            if r[1] == "UNSAT" and r[2] == V and r[3] == q["cnf_sha"]: add(key(q["choices"]), r[4] == q["proof_sha"])
    elif f.endswith(".jsonl"):
        for r in map(json.loads, open(P(f))):
            q = leaf.get(key(r["choices"]))
            if q and r["ok"] is True and r["rc"] == 20 and r["verdict"] == V and r["cnf_sha"] == q["cnf_sha"]: add(key(r["choices"]), r["proof_sha"] == q["proof_sha"])
    else:                                                           # line of the case file, formula hash equal, 20, ok, proof hash equal, s, verdict
        C = [json.loads(l) for l in open(P("g10-b/theory/w27_28/" + x[3]))]
        for r in csv.reader(open(P(f))):
            c = C[int(r[0])]; q = leaf.get(key(c["choices"]))
            if q and c["cnf_sha"] == q["cnf_sha"] and r[1] == "1" and r[2] == "20" and r[3] == "1" and r[6] == V: add(key(c["choices"]), r[4] == "1" and c["proof_sha"] == q["proof_sha"])
report("(27,28), cases of the configuration split up", len(leaf), len(got), sum(got.values()), set(leaf) - set(got))

ok = {}
for f in (L + "second_run_27_31.jsonl", "zar-sweep/g10/rerun2731_rows_2-4_3-18_4-5.jsonl", "g10-e/second_runs/27_31_at_82_pair_2.5-3.16-4.6.jsonl"):
    for r in map(json.loads, open(P(f))):
        if r["ok"] and r["rc"] == 20 and r["verdict"] == V: ok.setdefault(r["cnf_sha256"], set()).add(r["proof_sha256"])
N = list(csv.DictReader(open(P("g10-e/scan/cnfs2731.csv"))))
report("(27,31)", len(N), sum(r["cnf_sha256"] in ok for r in N), sum(r["proof_sha256"] in ok.get(r["cnf_sha256"], ()) for r in N), {r["cnf_sha256"] for r in N if r["cnf_sha256"] not in ok})
assert not bad, "refutations without a second run: %s" % bad
print("ALL REFUTATIONS HAVE A SECOND RUN")
