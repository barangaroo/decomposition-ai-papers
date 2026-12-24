"""foolaudit.py SCRATCH: builds a scratch mirror with a FABRICATED split cell, (10,14) ub 26 (false: ex = 28), whose CNF hashes are right and whose proof
hashes are invented, then tampers with it in several ways and runs audit.py on each version.  Nothing is written outside SCRATCH."""
import csv, hashlib, io, os, shutil, subprocess, sys
S = sys.argv[1] + "/mirror"; G = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")); R = os.path.join(G, "..", "..")
shutil.rmtree(S, ignore_errors=True); W = S + "/campaign/g10-e"; os.makedirs(W); T = S + "/tmp"; os.makedirs(T)
os.symlink(os.path.abspath(R + "/results"), S + "/results"); os.symlink(os.path.abspath(R + "/f42-work"), S + "/f42-work")
for f in os.listdir(G):
    if f.endswith(".py"): shutil.copy(G + "/" + f, W)
sys.path.insert(0, W); sys.dont_write_bytecode = True; os.chdir(W)
import cube2, enc2, ledger, cert
OK = cube2.OK; m, n, ub = 10, 14, 26
def fake(m, n, ub):
    L = ledger.Ledger(exclude={(m, n)}); rows = []; bh = ""; used = {}
    for i, p in enumerate(enc2.profiles(m, n, ub + 1, max(0, ub + 1 - L.U(m, n - 1)))):
        M = enc2.build(m, n, ub + 1, L.U, profile=p); used.update(M.used); B = cube2.Base(i, p, M, T); bh += B.sha + "\n"
        nodes = [(w,) for w in range(M.whi + 1)] if i == 0 else [()]
        for nd in nodes + ([("cover",)] if i == 0 else []):
            B.cnf(T + "/a", [[-x for x in B.lits(d)] for d in nodes] if nd == ("cover",) else [[x] for x in B.lits(nd)])
            rows.append(["girth10", m, n, ub, " ".join("%d^%d" % k for k in p.items()), " ".join(map(str, nd)) or "whole", cert.sha_file(T + "/a"), "f" * 64, 1, OK, "0.0"])
    M.used = used
    return cert.deps(m, n, ub, M, L), rows, ["girth10", m, n, ub, hashlib.sha256(bh.encode()).hexdigest(), "f" * 64, 1, OK, "0.0", "cube2 E=%d root=w profile=1 blocks=0 bases=1 runs=%d" % (ub + 1, len(rows))]
dep, cub, row = fake(m, n, ub)
# round 3: make the fabricated totals consistent, as the tightened audit compares them
row[5] = hashlib.sha256("".join(",".join(map(str, r)) + "\n" for r in cub).encode()).hexdigest(); row[6] = sum(r[8] for r in cub)
row[9] = "cube2 E=%d root=w profile=1 blocks=0 bases=%d runs=%d" % (ub + 1, len({r[4] for r in cub}), len(cub))
DF = "family,m,n,ub,uses_m,uses_n,uses_ub,source".split(",")
def run(name, dep, cub, rows, extra=()):
    for f, h, d in (("deps.csv", DF, dep), ("cubes.csv", cube2.CF, cub), ("bounds.csv", cert.FIELDS, rows)):
        with open(f, "w", newline="") as o: w = csv.writer(o, lineterminator="\n"); w.writerow(h); w.writerows(d)
    p = subprocess.run([sys.executable, "-B", "audit.py", *extra], capture_output=True, text=True, env={**os.environ, "G10_TMP": T})
    print("%-58s rc=%d | %s" % (name, p.returncode, " / ".join((p.stdout.strip() or p.stderr.strip()[-90:]).splitlines())[:230]), flush=True)
c = lambda r: [list(x) for x in r]
run("fabricated FALSE bound, right CNF hashes, fake proof hashes", dep, cub, [row])
run("missing leaf", dep, cub[:2] + cub[3:], [row])
run("missing cover", dep, [r for r in cub if r[5] != "cover"], [row])
z = c(cub); z[1][6] = "0" * 64; run("wrong leaf hash", dep, z, [row])
z = c(cub); z[1][9] = "TIMEOUT"; run("leaf not verified", dep, z, [row])
z = c([row]); z[0][3] = 25; run("ub lowered in bounds.csv only", dep, cub, z)
z = c(dep); k = next(i for i, d in enumerate(z) if d[7].startswith("verified")); z[k][6] -= 1; run("cited bound lowered", z, cub, [row])
run("one dep removed", dep[1:], cub, [row])
z = c([row]); z[0][5] = "0" * 64; run("row proof_sha changed (does not match cubes.csv)", dep, cub, z)
z = c([row]); z[0][3] = ub; z[0][4] = "0" * 64; run("bad duplicate row BEFORE the good one", dep, cub, z + [row])
run("cell not present", dep, cub, [row], ("10,14,20",))
# circular: A = (m,n,ub) cites B = (10,15,u); B cites A
B = ["girth10", 10, 15, 26, "0" * 64, "f" * 64, 1, OK, "0", "enc2 E=27 root=w"]
z = c(dep); k = next(i for i, d in enumerate(z) if d[4:6] == [10, 13]); z[k][6] = 26; z[k][7] = "monotone:ex(10;14)<=26:bounds.csv"
run("self citation", z, cub, [row])
z[k][7] = "monotone:ex(10;15)<=26:bounds.csv"; bd = [["girth10", 10, 15, 26, 10, 14, 26, "verified:bounds.csv"]]
run("2-cycle, B block after A", z + bd, cub, [row, B]); run("2-cycle, B block before A", bd + z, cub, [row, B])
run("2-cycle, B block split around A", bd + z + bd, cub, [row, B], ("10,14,26",))
