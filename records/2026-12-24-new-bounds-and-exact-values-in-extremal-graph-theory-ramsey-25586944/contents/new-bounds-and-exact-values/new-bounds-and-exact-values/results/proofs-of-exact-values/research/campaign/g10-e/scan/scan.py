#!/usr/bin/env python3
"""Implication scan for open girth-10 cells: IF the smaller cells have their table values, does g10-theory's
one-sided configuration LP exclude ex+1 edges?  Nothing here is a proof of a cell: every value listed under
'assumes' would first have to be proved.

scan.py TDIR side m n [lim_cols] [lim_cfg]
  TDIR = research/campaign/g10-theory of branch claude/exact-g10-theory (commit 729ac59), inside a checkout of the repo
         so that its relative paths resolve.  side 0: rows = m-side, side 1: rows = n-side.
U = chain.bounds(table cells with a+b < m+n): table values, the star bound, min-degree deletion; every value that the
cell enumeration READS is recorded.  Appends one JSON line to scan.jsonl next to this file."""
import fcntl, json, os, resource, sys, time
sys.path.insert(0, sys.argv[1])
import chain, local  # noqa: E402

side, m, n = map(int, sys.argv[2:5])
lc = float(sys.argv[5]) if len(sys.argv) > 5 else 1.5e6
lf = float(sys.argv[6]) if len(sys.argv) > 6 else 3e5
T = chain.table()
ex = T[m, n]
B = chain.bounds({k: v for k, v in T.items() if sum(k) < m + n}, stop=m + n - 1)
read = {}


class Rec(dict):
    def __getitem__(s, k):
        v = B[k]
        read[min(k), max(k)] = v
        return v


t0 = time.time()
r = dict(m=m, n=n, e=ex + 1, side=side, lim_cols=lc, lim_cfg=lf)
try:
    a, b = (m, n) if side == 0 else (n, m)
    c = local.Cell(a, b, ex + 1, Rec(), lc, lf)
    r.update(row_types=len(c.ty), col_types=sum(len(g) for g in c.g.values()), configs=len(c.cf), t_enum=round(time.time() - t0, 1))
    L = c.live(())
    r["live"] = len(L)
    st, z = c.lp(L, lambda i: 1 + c.cf[i][2])
    r["result"] = {"inf": "LP infeasible", "feas": "feasible", "numeric": "numeric trouble"}[st]
    if st == "inf": r["certificate"] = z
    if st == "feas": r["support"] = len(z)
except local.TooBig as x:
    r["result"] = "too big: %s" % x
r["seconds"] = round(time.time() - t0, 1)
r["maxrss_mb"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
r["assumes"] = [[p, q, v, "table" if T.get((p, q)) == v else "derived"] for (p, q), v in sorted(read.items())]
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "scan.jsonl"), "a") as f:
    fcntl.flock(f, fcntl.LOCK_EX)
    f.write(json.dumps(r) + "\n")
print(m, n, "side", side, {k: v for k, v in r.items() if k not in ("assumes", "certificate")}, flush=True)
