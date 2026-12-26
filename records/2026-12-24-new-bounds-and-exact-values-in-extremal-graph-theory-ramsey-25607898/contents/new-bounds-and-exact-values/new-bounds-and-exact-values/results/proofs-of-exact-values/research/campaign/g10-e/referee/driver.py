"""driver.py SCRATCH: scratch mirror; prove()/cube2.py with fake binaries that misbehave: can a non-verified run be recorded?
fake cadical / cake_lpr scripts stand in for the real ones, so this costs nothing."""
import os, shutil, subprocess, sys, stat
S = sys.argv[1] + "/mirror2"; G = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")); shutil.rmtree(S, ignore_errors=True)
W = S + "/campaign/g10-e"; os.makedirs(W); B = S + "/f42-work/bin"; os.makedirs(B); os.symlink(os.path.abspath(G + "/../../results"), S + "/results")
for f in os.listdir(G):
    if f.endswith(".py"): shutil.copy(G + "/" + f, W)
def binf(name, body): open(B + "/" + name, "w").write("#!/bin/bash\n" + body); os.chmod(B + "/" + name, 0o755)
CAD = 'P="${@: -1}"\n'; CAKE = 'P="${@: -1}"\n'
cases = {
 "honest pair": (CAD + 'echo "1 0" > "$P"; exit 20', CAKE + 'cat "$P" >/dev/null; echo "s VERIFIED UNSAT"'),
 "checker rejects": (CAD + 'echo "1 0" > "$P"; exit 20', CAKE + 'cat "$P" >/dev/null; echo "c empty clause not derived"'),
 "checker crashes after verdict text": (CAD + 'echo "1 0" > "$P"; exit 20', CAKE + 'cat "$P" >/dev/null; echo "s VERIFIED UNSAT"; exit 3'),
 "checker silent": (CAD + 'echo "1 0" > "$P"; exit 20', CAKE + 'cat "$P" >/dev/null'),
 "solver killed, checker says verified": (CAD + 'echo "1 0" > "$P"; kill -9 $$', CAKE + 'echo "s VERIFIED UNSAT"; cat "$P" >/dev/null'),
 "timeout, checker says verified": (CAD + 'echo "1 0" > "$P"; exit 0', CAKE + 'echo "s VERIFIED UNSAT"; cat "$P" >/dev/null'),
 "SAT": (CAD + 'echo "1 0" > "$P"; echo "s SATISFIABLE"; exit 10', CAKE + 'cat "$P" >/dev/null; echo "s VERIFIED UNSAT"'),
 "checker stops reading early": (CAD + 'head -c 3000000 /dev/zero > "$P"; exit 20', CAKE + 'head -c 10 "$P" >/dev/null; echo "s VERIFIED UNSAT"'),
 "early stop: solver exits 20 on SIGTERM without proof": (CAD + 'exec 9>"$P"; trap "exec 9>&-; exit 20" TERM; for i in $(seq 100); do sleep .1; done; exit 0', CAKE + 'cat "$P" >/dev/null; echo "c no proof"'),
 "only the cover fails": (CAD + 'C="${@: -2:1}"; echo "1 0" > "$P"; [[ $C == *cover* ]] && exit 10; N=$(basename $C .cnf); [[ $N == *_ ]] && exit 0; exit 20', CAKE + 'cat "$P" >/dev/null; echo "s VERIFIED UNSAT"'),
 "split, all ok": (CAD + 'C="${@: -2:1}"; echo "1 0" > "$P"; N=$(basename $C .cnf); [[ $N == *_ ]] && exit 0; exit 20', CAKE + 'cat "$P" >/dev/null; echo "s VERIFIED UNSAT"'),
}
os.chdir(W)
for name, (a, b) in cases.items():
    for f in ("bounds.csv", "deps.csv", "cubes.csv", "leaf_cache.csv"):
        if os.path.exists(f): os.remove(f)
    binf("cadical", a); binf("cake_lpr", b)
    arg = ["--ptl=1", "--workers=4"] if name.startswith("early") else ["--workers=1"]
    if name.startswith("early"): arg.append("--limit=5")
    p = subprocess.run([sys.executable, "-B", "cube2.py", "10", "14", "26", "--tl=5", *arg], capture_output=True, text=True, env={**os.environ, "G10_TMP": S}, timeout=80)
    n = {f: (len(open(f).read().splitlines()) - 1 if os.path.exists(f) else 0) for f in ("bounds.csv", "deps.csv", "cubes.csv")}
    ls = [l for l in p.stdout.splitlines() if "RESULT" in l]
    print("%-52s %s | %s %s" % (name, n, " ".join(ls[-1:])[8:110], p.stderr.strip()[-80:]), flush=True)
shutil.rmtree(S)
