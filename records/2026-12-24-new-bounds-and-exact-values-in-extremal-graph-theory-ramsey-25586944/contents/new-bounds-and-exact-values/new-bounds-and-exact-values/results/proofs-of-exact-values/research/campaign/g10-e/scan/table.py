#!/usr/bin/env python3
"""scan.jsonl (+ cond/) -> SCAN.md"""
import glob, json, os
H = os.path.dirname(os.path.abspath(__file__))
S = {}
for l in open(H + "/scan.jsonl"):
    r = json.loads(l)
    S[r["m"], r["n"], r["side"]] = r
C = {(r["m"], r["n"]): r for r in map(json.load, map(open, glob.glob(H + "/cond/*.json")))}
OPEN = [(25, 32), (26, 32), (27, 31), (27, 32), (29, 30)]
o = ["# Implication scan (g10-e's share)", "",
     "**Conditional results only. No cell is proved here.** Method and code: g10-theory, commit 729ac59.",
     "Each line says what follows for ex+1 edges IF the bounds in `assumes` (scan.jsonl) hold. These are table values of cells with smaller m+n and elementary bounds from them.", "",
     "| cell | side as rows | row types | column types | configurations | live | one-sided LP | table values read (derived ones in scan.jsonl) |", "|---|---|---|---|---|---|---|---|"]
for m, n in OPEN:
    for s in (0, 1):
        r = S.get((m, n, s))
        if r:
            t = [a for a in r["assumes"] if a[3] == "table"]
            o.append("| (%d,%d)=%d | %d | %s | %s | %s | %s | %s | %s |" % (m, n, r["e"] - 1, n if s else m, r.get("row_types", "-"), r.get("col_types", "-"),
                     r.get("configs", "-"), r.get("live", "-"), r["result"], " ".join("(%d,%d)=%d" % tuple(a[:3]) for a in t[-6:]) + (" and %d smaller" % (len(t) - 6) if len(t) > 6 else "")))
o += ["", "## Two-sided LP with SAT elimination (`implied.py`)", ""]
for (m, n), r in sorted(C.items()):
    o.append("- (%d,%d) <= %d follows from its `assumes` list: %s, %d refuted configurations (all `s VERIFIED UNSAT`), %.0f s." % (m, n, r["ex"], r["mode"], len(r["sat"]), r["seconds"]))
if not C: o.append("None finished yet.")
open(H + "/SCAN.md", "w").write("\n".join(o) + "\n")
