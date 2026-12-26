#!/usr/bin/env python3
"""implications.csv: one row per finished cell. Written only if check_cover.py's saved log (cover_<m>_<n>_<e>.txt) ends in COVER OK, with the ledger's sha256 unchanged
since. `assumes` = every table cell or step that any bound used in the case enumeration rests on (a superset of what is needed)."""
import csv, hashlib, os
from bounds import TABLE, STEPS
from cases import Cell
from run_cell import children, pc, pD, pt, H
CELLS = [(23, 32, 94), (25, 34, 103), (26, 33, 103), (26, 34, 105)]
out = []
for m, n, e in CELLS:
    led = H + "leaves/%d_%d_%d.tsv" % (m, n, e); log = H + "cover_%d_%d_%d.txt" % (m, n, e)
    if not os.path.exists(log) or not open(log).read().rstrip().endswith("COVER OK"): print("not finished", m, n); continue
    data = open(led, "rb").read(); s = hashlib.sha256(data).hexdigest()
    if s not in open(log).read(): print("ledger changed since the cover check", m, n); continue
    rows = [l.split("\t") for l in data.decode().splitlines()]; assert all(r[7] == "VERIFIED" for r in rows)
    c = Cell(m, n, e); stack = [(D, r, t, ()) for D, r, t in c.all()]; leaf = {tuple(r[:4]) for r in rows}
    from run_cell import fD, ft, fc
    while stack:                                   # same walk as check_cover.py, so that every bound used is touched
        j = stack.pop()
        if (fD(j[0]), str(j[1]), ft(j[2]), fc(j[3])) in leaf: c.pair_cuts(j[0]); continue
        stack += children(c, j)
    used = sorted(set().union(*(tr for _, tr in c.B.memo.values())))
    a = " & ".join("ex(%d;%d)<=%d%s" % (x, y, TABLE.get((x, y), 999) if (x, y) in TABLE else STEPS[x, y], "" if (x, y) in TABLE else "[step]") for x, y in used)
    out.append(["g8", m, n, e - 1, a, s, sum(int(r[6]) for r in rows), "s VERIFIED UNSAT (all %d CNFs)" % len(rows), round(sum(float(r[8]) for r in rows)),
                "encode_block.py via run_cell.py %d %d %d; leaves/%d_%d_%d.tsv" % (m, n, e, m, n, e)])
with open(H + "implications.csv", "w", newline="") as f:
    w = csv.writer(f, lineterminator="\n"); w.writerow("family,m,n,bound,assumes,ledger_sha,proof_bytes,verdict,seconds,encode_args".split(",")); w.writerows(out)
print("implications", [(r[1], r[2], r[3], r[4].count("ex(")) for r in out])
