"""rerun3.py m n ex SEED: stratified random rerun of a certified row: 2 runs over 20 s, 1 from a profile with a column of size >= 4, 5 from everything
else, and every cover.  CNF rebuilt from deps.csv with own unit clauses; cadical to disk, then cake_lpr (heap 1200, retry 2200); hashes compared."""
import csv, hashlib, os, random, re, subprocess, sys, time
sys.dont_write_bytecode = True
G = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")); sys.path.insert(0, G)
import enc2
m, n, ex, seed = map(int, sys.argv[1:5]); T = os.environ["G10_TMP"]; BIN = G + "/../../f42-work/bin/"
rd = lambda f: [r for r in csv.DictReader(open(G + "/" + f)) if (int(r["m"]), int(r["n"]), int(r["ub"])) == (m, n, ex)]
def sh(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()
D = {(int(r["uses_m"]), int(r["uses_n"])): int(r["uses_ub"]) for r in rd("deps.csv")}; cu = rd("cubes.csv"); rng = random.Random(seed)
lv = [r for r in cu if r["cube"] != "cover"]; pick = rng.sample([r for r in lv if float(r["seconds"]) > 20], 2)
big = lambda r: max(int(t.split("^")[0]) for t in r["profile"].split()) >= 4
pick.append(rng.choice([r for r in lv if big(r) and r not in pick])); pick += rng.sample([r for r in lv if r not in pick], 5); pick += [r for r in cu if r["cube"] == "cover"]
def units(M, nd):
    out = []
    def fix(g, v, lo, hi):
        if v > lo: out.append(g[v])
        if v < hi: out.append(-g[v + 1])
    if nd: fix(M.wg[0], nd[0], 0, M.whi)
    if len(nd) > 1:
        fix(M.rg[0], nd[1], M.rlo, M.rhi); D0 = nd[1]; s = sum(c - 1 for c in nd[2:2 + D0])
        for i, v in enumerate(nd[2:]):
            if i < D0: fix(M.cg[i], v, M.clo, M.chi)
            elif i < D0 + s: fix(M.rg[i - D0 + 1], v, M.rlo, M.rhi)
            else: fix(M.cg[i - s], v, M.clo, M.chi)
    return out
tup = lambda r: () if r["cube"] == "whole" else tuple(map(int, r["cube"].split()))
bad = 0; f, q, b = T + "/r3.cnf", T + "/r3.lrat", T + "/r3.base"
for p in sorted({r["profile"] for r in pick}):
    M = enc2.build(m, n, ex + 1, lambda a, c: D[a, c], profile={int(a): int(c) for a, c in (t.split("^") for t in p.split())}, blocks=True)
    nv, nc = M.enc.nv, len(M.enc.clauses); enc2.write(M.enc, b); M.enc = None
    for r in [r for r in pick if r["profile"] == p]:
        add = [[-l for l in units(M, tup(z))] for z in cu if z["profile"] == p and z["cube"] != "cover"] if r["cube"] == "cover" else [[l] for l in units(M, tup(r))]
        with open(f, "w") as o, open(b) as i:
            i.readline(); o.write("p cnf %d %d\n" % (nv, nc + len(add)))
            for c in iter(lambda: i.read(1 << 20), ""): o.write(c)
            for c in add: o.write(" ".join(map(str, c)) + " 0\n")
        c = sh(f) == r["cnf_sha"]; t = time.time(); rc = subprocess.run([BIN + "cadical", "-q", "--unsat", "--lrat", "--binary=false", f, q], stdout=subprocess.DEVNULL).returncode; ts = time.time() - t
        for heap in (1200, 2200):
            k = subprocess.run(["bash", "-c", 'ulimit -Sv unlimited; exec "$0" --CML_HEAP_SIZE=%d --CML_STACK_SIZE=200 "$1" "$2"' % heap, BIN + "cake_lpr", f, q], capture_output=True, text=True)
            v = (k.stdout.strip().splitlines() or [k.stderr.strip()[-80:] or "no output"])[-1]
            if v == "s VERIFIED UNSAT" and k.returncode == 0: break
        ps = sh(q) == r["proof_sha"] and os.path.getsize(q) == int(r["proof_bytes"]); ok = c and rc == 20 and ps and v == "s VERIFIED UNSAT" and k.returncode == 0; bad += not ok
        print("%-4s %s | %s | recorded %ss, now %.1fs | cnf %s | proof %s (%s bytes) | %s heap %d" % ("ok" if ok else "FAIL", p, r["cube"], r["seconds"], ts, c, ps, r["proof_bytes"], v, heap), flush=True)
        os.remove(f); os.remove(q)
    os.remove(b)
print("rerun3", m, n, ex, "seed", seed, "runs", len(pick), "bad", bad); sys.exit(bad > 0)
