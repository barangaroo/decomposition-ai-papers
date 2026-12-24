#!/usr/bin/env python3
"""Build certified.csv and deps.csv from levels/*.tsv.gz. A cell is written only if every level it uses
has the complete type list, all VERIFIED, and every other bound it uses is either proved in README.md or cited in deps.csv."""
import csv, gzip, hashlib, os, re
H = os.path.dirname(os.path.abspath(__file__)) + "/"
table = {(int(r["m"]), int(r["n"])): (int(r["ex"]), r["cert"]) for r in csv.DictReader(open(H + "../../results/bipartite-girth8-rect/exact_table.csv"))}
from encode_root import subcases
from run_raw import TRIV
S_ = lambda t: ",".join(map(str, t)) or "-"
star = lambda m, n: n + m * m // 4
B = "claude/exact-g8-b@9b0ab4d research/campaign/g8-b/certified.csv (audit.py re-run here: ALL OK)"
UB = {(15, 19): (50, B), (15, 20): (52, B), (15, 21): (53, B)}      # cited verified bounds
cert, deps = [], []


def level(m, n, k):
    p = H + "levels/%d_%d_%d_3.tsv.gz" % (m, n, k)
    if not os.path.exists(p): return None
    rows = [l.split("\t") for l in gzip.open(p, "rt").read().splitlines()]
    same = [tuple(r[:3]) for r in rows] == [(str(a), S_(b), S_(c)) for a, b, c in subcases(m, n, k, 3)]
    # types reduced to the trivial CNF need a proof from the full CNF (run_raw.py)
    q = H + "raw/%d_%d_%d_3.tsv.gz" % (m, n, k)
    if not os.path.exists(q): return None
    raw = [l.split("\t") for l in gzip.open(q, "rt").read().splitlines() if l]
    if [r[:3] for r in raw] != [r[:3] for r in rows if r[3] == TRIV] or any(r[6] != "VERIFIED" for r in raw): return None
    return rows if rows and same and all(r[6] == "VERIFIED" for r in rows) else None


def add(m, n, lv, how):
    """lv: levels used; None anywhere means missing -> not certified"""
    ex, c = table[m, n]
    if any(r is None for _, _, r in lv): print("not certified:", m, n); return
    allr = [r for _, _, rs in lv for r in rs]
    h = lambda i: hashlib.sha256("".join(r[i] + "\n" for r in allr).encode()).hexdigest() if allr else ""
    cert.append(["g8", m, n, ex, h(3), h(4), sum(int(r[5]) for r in allr) or "",
                 "s VERIFIED UNSAT (all %d CNFs)" % len(allr) if allr else "deletion", round(sum(float(r[7]) for r in allr)) if allr else "",
                 "encode_root.py rowmin 3; levels " + " ".join("%d_%d_%d_3" % (a, n, b) for a, b, _ in lv) if lv else how])
    for a, b, rs in lv:
        deps.append([m, n, "level (%d,%d,k=%d,rowmin=3) empty" % (a, n, b), len(rs), "levels/%d_%d_%d_3.tsv.gz" % (a, n, b)])
    deps.append([m, n, how, "", ""])
    deps.append([m, n, "lower bound ex>=%d" % ex, "", "results/bipartite-girth8-rect/certs/" + os.path.basename(c)])
    UB[m, n] = (ex, "this file")


def chain(m, n):
    k = table[m, n][0] + 1; lv = []
    while m >= 1:
        assert k > n or lv
        if k <= star(m, n): lv.append((m, k, level(m, n, k)))
        m, k = m - 1, k - 2
    return lv


def delete(m, n, axis, src):
    """ex+1 ones force a line of the given axis (size m or n) of degree <= floor((ex+1)/axis); delete it"""
    k = table[m, n][0] + 1
    if src not in UB: print("not certified:", m, n, "(missing bound)"); return
    u, where = UB[src]; size = {"row": m, "column": n}[axis]; r = k // size
    assert src == ((m - 1, n) if axis == "row" else (m, n - 1)) and k - r > u
    add(m, n, [], "deletion: %d ones force a %s of degree <=%d leaving >=%d > %d >= ex(%d;%d) [%s]" % (k, axis, r, k - r, u, *src, where))


STAR = "levels with fewer rows empty: star bound ex(m,n)<=n+floor(m^2/4), README.md"
add(15, 22, chain(15, 22), STAR)
add(16, 22, chain(16, 22), STAR)
delete(15, 23, "column", (15, 22))
delete(16, 23, "column", (16, 22))
for n in (19, 20, 21): delete(16, n, "row", (15, n))
for f, hd, rows in (("certified.csv", "family,m,n,ex,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args", cert),
                    ("deps.csv", "m,n,uses,cnfs,source", deps)):
    with open(H + f, "w", newline="") as o:
        w = csv.writer(o, lineterminator="\n"); w.writerow(hd.split(",")); w.writerows(rows)
print("certified", [(r[1], r[2], r[3]) for r in cert])
