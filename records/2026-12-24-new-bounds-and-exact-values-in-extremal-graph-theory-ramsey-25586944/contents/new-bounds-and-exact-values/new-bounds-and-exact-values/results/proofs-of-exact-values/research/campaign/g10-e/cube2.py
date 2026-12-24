#!/usr/bin/env python3
"""Certify ex(m,n) <= UB by column profiles and cubes (SOUNDNESS.md sections 3 and 5).

cube2.py m n UB [--profile=0|1] [--tl=60] [--grow=1.5] [--workers=4] [--file=bounds.csv] [--dry]
         [--blocks=1 (SOUNDNESS.md section 6)] [--only=i,j,..] [--limit=SECONDS] [--hyp=a,b:u;...]

--profile=1 (default): one base CNF per column profile that ball counting leaves (enc2.profiles).
--profile=0: a single base CNF.
A base CNF is first tried whole.  A node not refuted within its time limit is split on the exact
value of the next quantity in BFS order: w(0) (root rule w), deg row 0, the degrees of its columns
0..D-1, then of the rows of column 0, 1, ... (their positions follow from the degrees already
fixed), then of the columns of those rows.  After a timeout the next --probe (3)
levels get only --ptl (15) seconds before they are split further; then tl*grow applies.
While there are fewer than `workers` jobs, nodes older than --ptl seconds are split.
Leaves are base + unit clauses.  Every leaf, and for every split base the cover CNF (base +
negations of all its leaves), must be 's VERIFIED UNSAT'.  Leaves are listed in cubes.csv.
leaf_cache.csv keeps results by CNF sha256: a proof depends only on its CNF.
--hyp assumes extra bounds (feasibility experiments; forces --dry).  --only also forces --dry."""
import concurrent.futures as cf
import csv
import hashlib
import os
import shutil
import sys
import tempfile
import time

import enc2
import ledger
from cert import FIELDS, HERE, append, deps, prove, sha_file

CF = "family,m,n,ub,profile,cube,cnf_sha,proof_sha,proof_bytes,verdict,seconds".split(",")
CACHE = os.path.join(HERE, "leaf_cache.csv")
OK = "s VERIFIED UNSAT"


def order(node, rootw):
    """next quantity to split on, given node = tuple of values in BFS order"""
    if rootw:
        if not node:
            return ("w", 0)
        node = node[1:]
    k = len(node)
    if k == 0:
        return ("r", 0)
    D = node[0]
    if k <= D:
        return ("c", k - 1)
    s = sum(c - 1 for c in node[1:D + 1])
    if k <= D + s:
        return ("r", k - D)
    e = sum(d - 1 for d in node[D + 1:D + 1 + s])
    if k <= D + s + e:
        return ("c", k - 1 - s)
    return None


class Base:
    def __init__(self, i, prof, M, tmp):
        self.i, self.prof, self.M = i, prof, M
        p = "%s/base%d.cnf" % (tmp, i)
        enc2.write(M.enc, p)
        self.sha = sha_file(p)
        head, self.body = open(p).read().split("\n", 1)
        os.remove(p)
        self.nv, self.nc = map(int, head.split()[2:])
        self.leaves = []
        M.enc = None

    def cnf(self, path, cl):
        with open(path, "w") as f:
            f.write("p cnf %d %d\n" % (self.nv, self.nc + len(cl)))
            f.write(self.body)
            for c in cl:
                f.write(" ".join(map(str, c)) + " 0\n")

    def rng(self, kind):
        M = self.M
        return {"r": (M.rlo, M.rhi), "c": (M.clo, M.chi), "w": (0, getattr(M, "whi", 0))}[kind]

    def next(self, node):
        return order(node, self.M.root == "w")

    def lits(self, node):
        out, M = [], self.M
        for i in range(len(node)):
            kind, idx = self.next(node[:i])
            g = {"r": M.rg, "c": M.cg, "w": getattr(M, "wg", None)}[kind][idx]
            lo, hi = self.rng(kind)
            if node[i] > lo:
                out.append(g[node[i]])
            if node[i] < hi:
                out.append(-g[node[i] + 1])
        return out


def main():
    m, n, ub = map(int, sys.argv[1:4])
    o = dict((a[2:].split("=", 1) + ["1"])[:2] for a in sys.argv[4:])
    L = ledger.Ledger(exclude={(min(m, n), max(m, n))})
    for t in filter(None, o.get("hyp", "").split(";")):
        k, u = t.split(":")
        L.v[tuple(map(int, k.split(",")))] = (int(u), "HYPOTHESIS")
        o["dry"] = "1"
    if "only" in o:
        o["dry"] = "1"
    tl0, grow, limit = float(o.get("tl", 60)), float(o.get("grow", 1.5)), float(o.get("limit", 1e9))
    t0 = time.time()
    tmp = tempfile.mkdtemp(dir=os.environ.get("G10_TMP"))
    say = lambda *a: print("%7.0f" % (time.time() - t0), *a, flush=True)
    if o.get("profile", "1") == "1":
        clo = max(0, ub + 1 - L.U(m, n - 1))
        todo = list(enumerate(enc2.profiles(m, n, ub + 1, clo)))
        if "only" in o:
            todo = [t for t in todo if str(t[0]) in o["only"].split(",")]
    else:
        todo = [(0, None)]
    if not todo:
        sys.exit("no profile left: nothing for cake_lpr to check, so nothing is recorded (use cert.py)")
    cache = {}
    if os.path.exists(CACHE):
        for row in csv.reader(open(CACHE)):
            if row[0] != "cnf_sha" and (row[0] not in cache or row[3] == OK):
                cache[row[0]] = row
    failed, bases, used, pend = [], [], {}, set()

    probes, ptl = int(o.get('probe', 3)), float(o.get('ptl', 15))

    def work(B, node, pr, full):
        if failed:
            return B, node, pr, full, None, None
        p = "%s/%d_%s.cnf" % (tmp, B.i, "_".join(map(str, node)))
        B.cnf(p, [[x] for x in B.lits(node)])
        nw = int(o.get('workers', 4))
        tl = int(ptl if pr else full) + 1
        cs = sha_file(p)
        h = cache.get(cs)
        if h and (h[3] == OK or float(h[4]) >= 0.9 * tl):
            r = (h[3], h[1], int(h[2]), float(h[4]))
        else:
            r = prove(p, tl, early=lambda t: t > ptl and node and B.next(node) and len(pend) < nw)  # idle cores: split
            if r[0] in (OK, "TIMEOUT"):
                append(CACHE, ["cnf_sha", "proof_sha", "proof_bytes", "verdict", "seconds"],
                       [[cs, r[1], r[2], r[0], "%.1f" % r[3]]])
        os.remove(p)
        return B, node, pr, full, cs, r

    with cf.ThreadPoolExecutor(int(o.get("workers", 4))) as ex:
        for i, prof in todo:
            M = enc2.build(m, n, ub + 1, L.U, profile=prof, blocks=o.get('blocks') == '1')
            if M.trivial:
                sys.exit("trivial: use cert.py")
            used.update(M.used)
            B = Base(i, prof, M, tmp)
            bases.append(B)
            say("base", m, n, ub, i, prof, "slack", getattr(M, "slack", "-"), "root", M.root,
                "rowmin", M.rlo, "colmin", M.clo, "whi", getattr(M, "whi", "-"), B.sha[:16])
            pend.add(ex.submit(work, B, (), 0, tl0))
        while pend:
            done, _ = cf.wait(pend, return_when=cf.FIRST_COMPLETED)
            for f in done:
                pend.discard(f)
                B, node, pr, full, cs, r = f.result()
                if r is None:
                    continue
                st, ps, nb, sec = r
                if sec > 10 or st != OK:
                    say(B.i, node, st, nb, "%.1fs" % sec, "pending", len(pend))
                if st == OK:
                    B.leaves.append((node, cs, ps, nb, st, sec))
                elif st == "TIMEOUT" and B.next(node) and time.time() - t0 < limit:
                    lo, hi = B.rng(B.next(node)[0])
                    for d in range(hi, lo - 1, -1):
                        pend.add(ex.submit(work, B, node + (d,), pr - 1 if pr else probes, full if pr else full * grow))
                else:
                    failed.append((B.i, node, st))
                    say("FAILED", B.i, node, st, ps if st == "SAT" else "")
    if failed:
        say("RESULT NOT certified", m, n, ub, failed[:3])
        shutil.rmtree(tmp)
        return
    rows, tot, ok = [], 0, True
    for B in bases:
        B.leaves.sort()
        if [x[0] for x in B.leaves] != [()]:
            p = tmp + "/cover.cnf"
            B.cnf(p, [[-x for x in B.lits(l[0])] for l in B.leaves])
            r = prove(p, 3600)
            B.leaves.append((("cover",), sha_file(p), r[1], r[2], r[0], r[3]))
        for x in B.leaves:
            ok = ok and x[4] == OK
            tot += x[5]
            rows.append(["girth10", m, n, ub, " ".join("%d^%d" % kv for kv in (B.prof or {}).items()),
                         " ".join(map(str, x[0])) or "whole", x[1], x[2], x[3], x[4], "%.1f" % x[5]])
    shutil.rmtree(tmp)
    ph = hashlib.sha256("".join(",".join(map(str, q)) + "\n" for q in rows).encode()).hexdigest()
    bh = hashlib.sha256("".join(B.sha + "\n" for B in bases).encode()).hexdigest()
    say("RESULT", m, n, ub, "bases", len(bases), "runs", len(rows), "ALL VERIFIED" if ok else "NOT certified",
        "cpu %.0fs" % tot)
    if ok and rows and "dry" not in o:
        M = bases[0].M
        M.used = used
        append(os.path.join(HERE, "deps.csv"),
               "family,m,n,ub,uses_m,uses_n,uses_ub,source".split(","), deps(m, n, ub, M, L))
        append(os.path.join(HERE, "cubes.csv"), CF, rows)
        append(os.path.join(HERE, o.get("file", "bounds.csv")), FIELDS,
               [["girth10", m, n, ub, bh, ph, sum(int(q[8]) for q in rows), OK, "%.1f" % tot,
                 "cube2 E=%d root=w profile=%s blocks=%s bases=%d runs=%d" % (ub + 1, o.get("profile", "1"), o.get("blocks", "0"), len(bases), len(rows))]])


if __name__ == "__main__":
    main()
