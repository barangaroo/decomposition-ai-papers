#!/usr/bin/env python3
"""Writes inputs2731.json: cells proved elsewhere, from git.  inputs2731.py  (needs the refs origin/claude/exact-g10-theory, -g10-b fetched).
Sources: the two old ledgers (cake_lpr rows); g10-theory cells/*.json; g10-b theory/26_26.json and 25_30.json (the coordinator confirmed both as proved on 23 Dec).  Star bound: A006856 as in chain.py."""
import csv, json, os, subprocess
S = os.path.dirname(os.path.abspath(__file__)); R = S + "/../../../results/"; k = {}; src = {}
def put(a, b, v, s):
    if v < k.get((a, b), 10**9): k[a, b] = v; src[a, b] = s
for f in ("certified_upper.csv", "certify/aux_certified.csv"):
    for r in csv.DictReader(open(R + "bipartite-girth10-rect/" + f)):
        if r["cake_lpr_verdict"].strip() == "s VERIFIED UNSAT": put(int(r["m"]), int(r["n"]), int(r["ex"]), f)
git = lambda *a: subprocess.run(["git", "-C", S, *a], capture_output=True, text=True, check=True).stdout
for ref, d in (("origin/claude/exact-g10-theory", "research/campaign/g10-theory/cells"), ("origin/claude/exact-g10-b", "research/campaign/g10-b/theory")):
    h = git("rev-parse", "--short", ref).strip()
    for p in git("ls-tree", "-r", "--full-tree", "--name-only", ref, d + "/").split():
        q = os.path.basename(p)[:-5].split("_")
        if p.endswith(".json") and len(q) == 2 and (d.endswith("cells") or q in (["26", "26"], ["25", "30"])):
            j = json.loads(git("show", ref + ":" + p))
            if j.get("complete", True): put(int(q[0]), int(q[1]), j["ex"], "%s@%s" % (ref[7:], h))
F = [l.split() for l in open(R + "elementary-bounds/a006856.txt") if l.strip() and l[0] != "#"]
for a, b in ((int(x), int(y)) for x, y in F):
    if a <= 24:
        for n in range(1, 45): put(min(a, n), max(a, n), n + b, "star bound A006856")
json.dump([[a, b, v] for (a, b), v in sorted(k.items())], open(S + "/inputs2731.json", "w"))
json.dump({"%d,%d" % c: s for c, s in sorted(src.items()) if "star" not in s}, open(S + "/inputs2731_sources.json", "w"), indent=0)
print(len(k), "bounds;", {c: k.get(c) for c in ((25, 30), (26, 26), (23, 30), (24, 30), (26, 29))})
