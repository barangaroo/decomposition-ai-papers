#!/usr/bin/env python3
"""Generates inputs_used2731.csv: every bound ex(a,b) <= v that the (27,31) records read, with its status, from the records and
inputs2731.json / inputs2731_sources.json (made by inputs2731.py).  Nothing here is written by hand.
status: trivial | proved cell | star bound | deletion (one or more minimum-degree deletions, the chain is given) | OPEN."""
import csv, glob, json, os
S = os.path.dirname(os.path.abspath(__file__))
kn = {(a, b): v for a, b, v in json.load(open(S + "/inputs2731.json"))}
src = {tuple(map(int, k.split(","))): s for k, s in json.load(open(S + "/inputs2731_sources.json")).items()}
read = {}
for f in ["hybrid_g10e.jsonl"] + sorted(os.path.relpath(p, S) for p in glob.glob(S + "/ledger2731/pairs*.jsonl")):
    for l in open(S + "/" + f):
        r = json.loads(l)
        if (r["m"], r["n"], r["e"]) == (27, 31, 82):
            for a, b, v in r["assumes"]: read.setdefault((a, b), {}).setdefault(v, 0); read[a, b][v] += 1
C, how = {}, {}
for t in range(2, 59):
    for a in range(1, t // 2 + 1):
        b = t - a; z = [(b, "trivial", "one row") if a == 1 else (b + 1, "trivial", "two rows share at most one column") if a == 2 else (a * b, "trivial", "complete bipartite")]
        if (a, b) in kn: z.append((kn[a, b], "proved cell", src[a, b]) if (a, b) in src else (kn[a, b], "star bound", "A006856"))
        for x, q in ((b, tuple(sorted((a, b - 1)))), (a, (a - 1, b))):
            if q in C: z.append((C[q] * x // (x - 1), "deletion", q))
        C[a, b], *how[a, b] = min(z, key=lambda y: (y[0], ("proved cell", "trivial", "star bound", "deletion").index(y[1])))
def chain(c):
    k, s = how[c]
    return "(%d,%d)<=%d" % (*c, C[c]) + (" <- " + chain(s) if k == "deletion" else " [%s: %s]" % (k, s))
out = []
for c in sorted(read, key=lambda c: (sum(c), c)):
    for v, cnt in sorted(read[c].items()): out.append([*c, v, cnt, how[c][0] if C[c] <= v else "OPEN", C[c], chain(c)])
with open(S + "/inputs_used2731.csv", "w") as f:
    w = csv.writer(f, lineterminator="\n"); w.writerow("m,n,value_read,records,status,best_proved,derivation".split(",")); w.writerows(out)
from collections import Counter
print(len(read), "cells read;", dict(Counter(r[4] for r in out)))
for r in out:
    if r[4] == "OPEN": print("OPEN", r[:4], "best proved", r[5], r[6])
