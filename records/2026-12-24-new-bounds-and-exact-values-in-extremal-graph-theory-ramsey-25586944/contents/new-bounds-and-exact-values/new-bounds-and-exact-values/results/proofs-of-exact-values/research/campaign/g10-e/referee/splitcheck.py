"""splitcheck.py: (22,25)<=63.  Own check that the leaves of every split profile form a complete split tree (every inner node has all
children lo..hi), no leaf is a prefix of another, totals agree with bounds.csv, hashes of the combined rows agree."""
import csv, collections, hashlib, os, regen, enc2
G = regen.G; key = ("22", "25", "63")
row = [r for r in csv.DictReader(open(G + "/bounds.csv")) if (r["m"], r["n"], r["ub"]) == key]; assert len(row) == 1; row = row[0]
allk = [(r["m"], r["n"], r["ub"]) for f in ("bounds.csv",) for r in csv.DictReader(open(G + "/" + f))]; print("duplicate rows in bounds.csv:", len(allk) - len(set(allk)))
cu = [r for r in csv.DictReader(open(G + "/cubes.csv")) if (r["m"], r["n"], r["ub"]) == key]
print(row["encode_args"], "| rows", len(cu), "| bytes", sum(int(r["proof_bytes"]) for r in cu) == int(row["proof_bytes"]), "| all verified", all(r["verdict"] == "s VERIFIED UNSAT" for r in cu), "| min proof bytes", min(int(r["proof_bytes"]) for r in cu))
txt = "".join(",".join(r[k] for k in ("family", "m", "n", "ub", "profile", "cube", "cnf_sha", "proof_sha", "proof_bytes", "verdict", "seconds")) + "\n" for r in cu)
print("combined proof hash", hashlib.sha256(txt.encode()).hexdigest() == row["proof_sha"], "| distinct cnf", len({r["cnf_sha"] for r in cu}))
D = regen.deps[22, 25, 63]; print("deps", len(D), "bad", [k for k, (u, s) in D.items() if not s.endswith("bounds.csv") and not regen.check(*k, u, s)], "own-thread", [(k, v) for k, v in D.items() if v[1].endswith("bounds.csv")])
U = lambda a, b: D[a, b][0]; clo = 64 - U(22, 24); rlo = max(0, 64 - U(21, 25)); rhi = min(25, 64 - 21 * rlo); chi = min(22, 64 - 24 * clo)
whi = min(21, max(w for w in range(22) if rlo + w * max(0, rlo - 1) <= 25 and 1 + w + w * max(0, rlo - 1) * max(0, clo - 1) <= 22))
P = enc2.profiles(22, 25, 64, clo); print("rows", rlo, rhi, "cols", clo, chi, "whi", whi, "profiles", len(P), "all present", {" ".join("%d^%d" % k for k in p.items()) for p in P} == {r["profile"] for r in cu})
def kind(nd):            # own statement of the BFS order: w(0); D; its D columns; their rows; the columns of those rows
    if len(nd) == 0: return 0, whi
    if len(nd) == 1: return rlo, rhi
    D = nd[1]; k = len(nd) - 2
    if k < D: return clo, chi
    s = sum(c - 1 for c in nd[2:2 + D])
    return (rlo, rhi) if k < D + s else (clo, chi)
for p in sorted({r["profile"] for r in cu}):
    L = [r["cube"] for r in cu if r["profile"] == p]
    if L == ["whole"]: continue
    nodes = {tuple(map(int, c.split())) for c in L if c != "cover"}; inner = {n[:i] for n in nodes for i in range(len(n))}
    miss = [n + (d,) for n in inner for d in range(kind(n)[0], kind(n)[1] + 1) if n + (d,) not in nodes | inner]
    print(p, "leaves", len(nodes), "covers", L.count("cover"), "inner", len(inner), "missing children", miss[:3], "leaf also inner", len(nodes & inner), "depth", max(map(len, nodes)))
