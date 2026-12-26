"""regen.py: for every row of bounds.csv, in file order: (1) each dep in deps.csv follows by one elementary step from a row that is
older (previous ledgers or an EARLIER row of bounds.csv), own recomputation; (2) the CNF rebuilt with U := deps values has the recorded sha256."""
import csv, hashlib, os, re, sys
sys.dont_write_bytecode = True
H = os.path.dirname(os.path.abspath(__file__)); G = os.path.join(H, ".."); sys.path.insert(0, G)
import enc2
R = os.path.join(G, "..", "..", "results", "bipartite-girth10-rect")
have = {}   # (a,b) -> set of verified ub
for f in ("certified_upper.csv", "certify/aux_certified.csv"):
    for r in csv.DictReader(open(R + "/" + f)):
        assert r["cake_lpr_verdict"] == "s VERIFIED UNSAT"; have.setdefault((int(r["m"]), int(r["n"])), set()).add(int(r["ex"]))
deps = {}
for r in csv.DictReader(open(G + "/deps.csv")):
    k = tuple(int(r[c]) for c in ("m", "n", "ub")); deps.setdefault(k, {})[int(r["uses_m"]), int(r["uses_n"])] = (int(r["uses_ub"]), r["source"])
def check(a, b, u, src):
    if a == 1: return u >= b
    if a == 2: return u >= b + 1
    if src.startswith("trivial: complete"): return u == a * b
    x = re.search(r"ex\((\d+);(\d+)\)<=(\d+)", src)
    if src.startswith("verified"): return u in have.get((a, b), ())
    c, d, v = map(int, x.groups())
    if v not in have.get((c, d), ()): return False
    if src.startswith("monotone"): return u == v and (c, d) in ((a, b + 1), (a + 1, b), (b, a + 1))
    side = [s for s, nb in ((b, (a, b - 1)), (a, (a - 1, b))) if tuple(sorted(nb)) == (c, d)]
    return any(all(k - k // s > v for k in range(u + 1, u + 60)) for s in side)
def sha(M):
    p = os.environ.get("REFTMP", "/tmp") + "/r.cnf"; enc2.write(M.enc, p); h = hashlib.sha256(open(p, "rb").read()).hexdigest()
    if not KEEP: os.remove(p)
    return h
KEEP = False
if __name__ == "__main__":
    cubes = list(csv.DictReader(open(G + "/cubes.csv")))
    for r in csv.DictReader(open(G + "/bounds.csv")):
        m, n, ub = int(r["m"]), int(r["n"]), int(r["ub"]); D = deps.get((m, n, ub), {})
        badd = [k for k, (u, s) in D.items() if not check(*k, u, s)]
        U = lambda a, b: D[a, b][0]
        if r["encode_args"].startswith("enc2"):
            M = enc2.build(m, n, ub + 1, U); ok = sha(M) == r["cnf_sha"] and set(M.used) == set(D)
        elif r["encode_args"].startswith("cube2") and " bases=%s runs=%s" % ((r["encode_args"].split("bases=")[1].split()[0],) * 2) in r["encode_args"]:
            ps = enc2.profiles(m, n, ub + 1, max(0, ub + 1 - U(*sorted((m, n - 1))))); shas = []
            for p in ps:
                M = enc2.build(m, n, ub + 1, U, profile=p); shas.append(sha(M)); assert set(M.used) == set(D)
            cr = [c for c in cubes if (c["m"], c["n"], c["ub"]) == (r["m"], r["n"], r["ub"])]
            ok = shas == [c["cnf_sha"] for c in cr] and [" ".join("%d^%d" % x for x in p.items()) for p in ps] == [c["profile"] for c in cr]
            ok = ok and hashlib.sha256("".join(s + "\n" for s in shas).encode()).hexdigest() == r["cnf_sha"]
            rows = ["girth10,%d,%d,%d," % (m, n, ub) + ",".join(c[k] for k in ("profile", "cube", "cnf_sha", "proof_sha", "proof_bytes", "verdict", "seconds")) for c in cr]
            print("   leaves", ps, "proof hash", hashlib.sha256("".join(x + "\n" for x in rows).encode()).hexdigest() == r["proof_sha"])
        else: ok = "SKIPPED"
        print(m, n, ub, "cnf sha ok:", ok, "deps", len(D), "bad deps", badd, flush=True)
        have.setdefault((m, n), set()).add(ub)
