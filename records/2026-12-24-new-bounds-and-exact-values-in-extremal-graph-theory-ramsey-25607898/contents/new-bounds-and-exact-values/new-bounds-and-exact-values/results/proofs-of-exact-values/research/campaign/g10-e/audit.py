#!/usr/bin/env python3
"""Audit of bounds.csv and certified.csv.  It solves nothing, so a clean audit is NOT proof verification:
it shows that the records are consistent, not that a proof exists (recheck.py reruns proofs).
 1. each citation in deps.csv is trivial, a verified row, or one elementary step from one
    (deleting one minimum-degree vertex, or monotonicity in the sides), recomputed here;
 2. a cited row of this thread has its deps block EARLIER in deps.csv (no circular citation);
 3. every CNF is rebuilt with U = the cited bounds only, and all sha256 values are compared, leaves and cover included.
    For cube2 rows, proof_sha, proof_bytes and the run count are compared with cubes.csv.  Duplicate rows are errors.
Exit status 1 if anything is bad.  Usage: audit.py [m,n,ub ...] (default: all; a selection does not audit the cells it cites)"""
import csv, hashlib, os, re, sys, tempfile
import cube2, enc2, ledger
from cert import sha_file
H = ledger.HERE
OK = "s VERIFIED UNSAT"
rd = lambda f: list(csv.DictReader(open(os.path.join(H, f)))) if os.path.exists(os.path.join(H, f)) else []


def step(e_of, s, u):
    e = u
    while (e + 1) - (e + 1) // s <= u: e += 1
    return e


def main():
    want = {tuple(map(int, a.split(","))) for a in sys.argv[1:]}
    old = {}
    for name, p in ledger.OLD:
        for r in csv.DictReader(open(p)):
            if r["cake_lpr_verdict"].strip() == OK: old[name, int(r["m"]), int(r["n"])] = int(r["ex"])
    mine, dup = {}, 0
    for f in ("bounds.csv", "certified.csv"):
        for r in rd(f):
            k = (f, int(r["m"]), int(r["n"]), int(r.get("ub") or r["ex"]))
            if k in mine: dup += 1; print("BAD duplicate row", k)
            mine[k] = r
    if want - {k[1:] for k in mine}: sys.exit("no such row: %s" % (want - {k[1:] for k in mine}))
    blocks = {}
    for i, r in enumerate(rd("deps.csv")):
        blocks.setdefault(tuple(int(r[k]) for k in ("m", "n", "ub")), []).append((i, r))
    cubes = {}
    for r in rd("cubes.csv"): cubes.setdefault(tuple(int(r[k]) for k in ("m", "n", "ub")), []).append(r)
    bad, n_ok = dup, 0
    tmp = tempfile.mkdtemp(dir=os.environ.get("G10_TMP"))
    for (f, m, n, ub), row in mine.items():
        if want and (m, n, ub) not in want: continue
        err, U = [], {}
        bl = blocks.get((m, n, ub), [])
        if row["verdict"] != OK or int(row["proof_bytes"]) == 0: err.append("verdict/proof")
        first = bl[0][0] if bl else -1

        def cited(a, b, u, src):
            if src.startswith(("bounds.csv", "certified.csv")):
                if row_ok(src, a, b, u) and blocks[a_b(src, a, b, u)][-1][0] < first: return True
            return old.get((src, a, b)) == u

        def a_b(src, a, b, u):
            return next(k[1:] for k in mine if k[0] == src and {k[1], k[2]} == {a, b} and k[3] == u)

        def row_ok(src, a, b, u):
            return any(k[0] == src and {k[1], k[2]} == {a, b} and k[3] == u for k in mine)

        for _, r in bl:
            a, b, u, s = int(r["uses_m"]), int(r["uses_n"]), int(r["uses_ub"]), r["source"]
            U[a, b] = u
            g = re.match(r"(mindeg-deletion|monotone):ex\((\d+);(\d+)\)<=(\d+):(.*)", s)
            if s.startswith("trivial"): good = u == (b if a == 1 else b + 1 if a == 2 else a * b)
            elif s.startswith("verified:"): good = cited(a, b, u, s[9:])
            elif g:
                p, q, v = map(int, g.group(2, 3, 4))
                good = cited(p, q, v, g.group(5))
                if g.group(1) == "monotone": good &= u == v and p >= a and q >= b
                else: good &= any(tuple(sorted(nb)) == (p, q) and u == step(None, sd, v) for sd, nb in ((b, (a, b - 1)), (a, (a - 1, b))))
            else: good = False
            if not good: err.append("citation %s,%s,%s %s" % (a, b, u, s))
        look = lambda a, b: U[a, b]
        ar = dict(t.split("=") for t in row["encode_args"].split() if "=" in t)
        try:
            if row["encode_args"].startswith("enc2"):
                M = enc2.build(m, n, ub + 1, look, root=ar["root"]); p = tmp + "/a.cnf"; enc2.write(M.enc, p)
                if sha_file(p) != row["cnf_sha"]: err.append("cnf hash")
            elif row["encode_args"].startswith("cube2"):
                assert ar["profile"] == "1"
                rows = cubes[m, n, ub]; bh = ""; seen = 0
                P = enc2.profiles(m, n, ub + 1, max(0, ub + 1 - look(min(m, n - 1), max(m, n - 1))))
                if not P: err.append("no profiles")
                for i, prof in enumerate(P):
                    M = enc2.build(m, n, ub + 1, look, profile=prof, blocks=ar.get("blocks") == "1")
                    B = cube2.Base(i, prof, M, tmp); bh += B.sha + "\n"
                    mine_ = [r for r in rows if r["profile"] == " ".join("%d^%d" % kv for kv in prof.items())]
                    leaves = [r for r in mine_ if r["cube"] != "cover"]; seen += len(mine_)
                    nodes = [() if r["cube"] == "whole" else tuple(map(int, r["cube"].split())) for r in leaves]
                    if nodes != [()] and sum(r["cube"] == "cover" for r in mine_) != 1: err.append("cover missing")
                    for r, nd in zip(leaves, nodes):
                        B.cnf(tmp + "/a.cnf", [[x] for x in B.lits(nd)])
                        if sha_file(tmp + "/a.cnf") != r["cnf_sha"] or r["verdict"] != OK: err.append("leaf %s" % (nd,))
                    for r in mine_:
                        if r["cube"] == "cover":
                            B.cnf(tmp + "/a.cnf", [[-x for x in B.lits(nd)] for nd in nodes])
                            if sha_file(tmp + "/a.cnf") != r["cnf_sha"] or r["verdict"] != OK: err.append("cover")
                ph = hashlib.sha256("".join(",".join(r.values()) + "\n" for r in rows).encode()).hexdigest()
                if ph != row["proof_sha"] or sum(int(r["proof_bytes"]) for r in rows) != int(row["proof_bytes"]) \
                        or int(ar["runs"]) != len(rows) or int(ar["bases"]) != len(P): err.append("totals")
                if seen != len(rows): err.append("stray cube rows")
                if hashlib.sha256(bh.encode()).hexdigest() != row["cnf_sha"]: err.append("base hash")
            else: err.append("unknown encode_args")
        except KeyError as e: err.append("missing %s" % e)
        print(f, m, n, ub, "OK" if not err else "BAD %s" % err[:4], flush=True)
        bad += bool(err); n_ok += not err
    print("audit: ok", n_ok, "bad", bad)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
