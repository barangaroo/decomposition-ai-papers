#!/usr/bin/env python3
"""cnflist2731.py  ->  cnfs2731.csv + summary: every refuted CNF of the (27,31)@82 records, one line each.

Reads the record files listed in FILES (missing ones are named, not skipped silently).  Rows keep the order in which the refutations
were made: `after` = number of earlier refutations of the same record whose configurations the CNF excludes, so a record is redone with
its rows in order.  seconds = wall seconds of cadical | cake_lpr on the machine that ran it; empty when the record has none.
Attempts that hit the time limit are not in the records, so the hours are those of the successful proofs only."""
import collections, csv, json, os
S = os.path.dirname(os.path.abspath(__file__))
FILES = [("hybrid", "hybrid_g10e.jsonl"), ("pairs", "ledger2731/pairs_g10a.jsonl"), ("pairs", "ledger2731/pairs.jsonl"),
         ("pairs", "ledger2731/pairs_g10b.jsonl"), ("pairs", "ledger2731/pairs_g8a.jsonl"), ("pairs", "ledger2731/pairs_g10theory.jsonl")]
fmt = lambda p: " ".join("%d:%d" % (int(a), int(b)) for a, b in sorted(dict(p or {}).items(), key=lambda x: int(x[0])))
T = collections.defaultdict(lambda: [0, 0, 0, 0.0, 0, 0, 0]); seen = set(); n = 0
with open(S + "/cnfs2731.csv", "w", newline="") as g:
    w = csv.writer(g, lineterminator="\n")
    w.writerow("file encoder column_profile row_profile root_config after cnf_sha256 verdict seconds proof_sha256 proof_bytes".split())
    for kind, f in FILES:
        if not os.path.exists(S + "/" + f): print("absent:", f); continue
        for l in open(S + "/" + f):
            r = json.loads(l)
            if (r["m"], r["n"], r["e"]) != (27, 31, 82): continue
            p, q = fmt(r["profile"]), fmt(r.get("rprofile"))
            assert (p, q) not in seen, ("stored twice", p, q); seen.add((p, q)); t = T[p]; t[0] += 1
            if kind == "hybrid":                                # these records group the refutations in steps
                seq = []
                for st in r["steps"]: k = len(seq); seq += [(k, x) for x in st["refuted"]]
            else: seq = [(x["after"], x) for x in r["refuted"]]
            t[6] += not seq
            for k, x in seq:
                assert x["verdict"] == "s VERIFIED UNSAT", (p, q, x)
                s = x.get("seconds"); n += 1; t[1] += 1; t[2] += s is None; t[3] += s or 0; t[4] = max(t[4], s or 0); t[5] += x.get("proof_bytes") or 0
                w.writerow([f, kind, p, q, x["config"], k, x["cnf_sha"], x["verdict"], "" if s is None else s, x.get("proof_sha", ""), x.get("proof_bytes", "")])
print("%-32s %7s %6s %8s %9s %8s %8s" % ("column profile", "records", "CNFs", "no time", "hours", "max s", "GB"))
for p, t in sorted(T.items()): print("%-32s %7d %6d %8d %9.2f %8.0f %8.1f" % (p, t[0], t[1], t[2], t[3] / 3600, t[4], t[5] / 1e9))
print("%d column profiles, %d records, %d CNFs (%d without a time; %d records need none, LP only), %.2f solver hours, longest %.0f s, %.1f GB of proof" % (
    len(T), sum(t[0] for t in T.values()), n, sum(t[2] for t in T.values()), sum(t[6] for t in T.values()), sum(t[3] for t in T.values()) / 3600, max(t[4] for t in T.values()), sum(t[5] for t in T.values()) / 1e9))
