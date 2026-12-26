"""rerun.py SEED K: rebuild K random short leaves (<10 s) plus one cover of (22,25)<=63 with own unit clauses, run cadical, then cake_lpr
(sequentially, proof on disk), compare CNF and proof hashes with cubes.csv."""
import csv, collections, hashlib, os, random, subprocess, sys, time, regen, enc2
G = regen.G; T = os.environ["G10_TMP"]; BIN = G + "/../../f42-work/bin/"
sh = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
cu = [r for r in csv.DictReader(open(G + "/cubes.csv")) if (r["m"], r["n"], r["ub"]) == ("22", "25", "63")]
rng = random.Random(int(sys.argv[1])); pick = rng.sample([r for r in cu if float(r["seconds"]) < 10 and r["cube"] != "cover"], int(sys.argv[2]))
pick.append(rng.choice([r for r in cu if r["cube"] == "cover"])); D = regen.deps[22, 25, 63]
def units(M, nd):       # literals fixing w(0), deg row 0, deg of its columns, of their rows, of the columns of those rows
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
for p in sorted({r["profile"] for r in pick}):
    prof = {int(a): int(b) for a, b in (t.split("^") for t in p.split())}
    M = enc2.build(22, 25, 64, lambda a, b: D[a, b][0], profile=prof); base = len(M.enc.clauses)
    for r in [r for r in pick if r["profile"] == p]:
        if r["cube"] == "cover": add = [[-l for l in units(M, tuple(map(int, q["cube"].split())))] for q in cu if q["profile"] == p and q["cube"] != "cover"]
        else: add = [[l] for l in units(M, () if r["cube"] == "whole" else tuple(map(int, r["cube"].split())))]
        M.enc.clauses[base:] = add; f = T + "/rr.cnf"; q = T + "/rr.lrat"; enc2.write(M.enc, f)
        rc = subprocess.run([BIN + "cadical", "-q", "--unsat", "--lrat", "--binary=false", f, q], stdout=subprocess.DEVNULL).returncode
        c = subprocess.run(["bash", "-c", "ulimit -Sv unlimited; exec \"$0\" --CML_HEAP_SIZE=1200 --CML_STACK_SIZE=200 \"$1\" \"$2\"", BIN + "cake_lpr", f, q], capture_output=True, text=True)
        print(p, "|", r["cube"], "| cnf", sh(f) == r["cnf_sha"], "| rc", rc, "| proof", sh(q) == r["proof_sha"], os.path.getsize(q) == int(r["proof_bytes"]), "|", c.stdout.strip().splitlines()[-1:], c.returncode, flush=True)
        os.remove(f); os.remove(q)
    del M
