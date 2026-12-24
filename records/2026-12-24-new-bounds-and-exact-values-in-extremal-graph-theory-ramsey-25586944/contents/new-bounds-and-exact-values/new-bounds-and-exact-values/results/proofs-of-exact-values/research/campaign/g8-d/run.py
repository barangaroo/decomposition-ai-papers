#!/usr/bin/env python3
"""Certify every SAT case in cases.json: encode, solve (cadical --lrat), stream the proof through
a hash into cake_lpr (FIFOs, nothing stored).  Appends to cases.csv. Usage: run.py WORKDIR [name ...]"""
import csv, hashlib, json, os, subprocess, sys, threading, time
H = os.path.dirname(os.path.abspath(__file__)); B = os.path.join(H, "../../f42-work/bin")
W = sys.argv[1]; os.makedirs(W, exist_ok=True)
F = "case,m,n,edges,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args".split(",")

def one(c):
    f = {k: os.path.join(W, c["case"] + "." + k) for k in ("cnf", "p1", "p2")}
    subprocess.run([sys.executable, H + "/encode_root.py", str(c["m"]), str(c["n"]), str(c["edges"]),
                    f["cnf"]] + c["args"].split(), check=True)
    sha = hashlib.sha256(open(f["cnf"], "rb").read()).hexdigest()
    for k in ("p1", "p2"):
        if os.path.exists(f[k]): os.remove(f[k])
        os.mkfifo(f[k])
    t0 = time.time()
    ck = subprocess.Popen([B + "/cake_lpr", "--CML_HEAP_SIZE=2500", "--CML_STACK_SIZE=300", f["cnf"], f["p2"]],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    sv = subprocess.Popen([B + "/cadical", "-q", "--unsat", "--lrat", "--binary=false", f["cnf"], f["p1"]],
                          stdout=subprocess.PIPE, text=True)
    h = hashlib.sha256(); nb = [0]
    def pump():
        with open(f["p1"], "rb") as s, open(f["p2"], "wb") as d:
            while b := s.read(1 << 20):
                h.update(b); nb[0] += len(b); d.write(b)
    th = threading.Thread(target=pump, daemon=True); th.start()
    so = sv.communicate()[0]; th.join(600); co = ck.communicate()[0]
    v = (co.strip().splitlines() or ["(no output)"])[-1]
    if sv.returncode != 20 or ck.returncode != 0:
        v = "FAILED solver_rc=%d cake_rc=%d %s" % (sv.returncode, ck.returncode, v)
    for p in f.values(): os.remove(p)
    r = [c["case"], c["m"], c["n"], c["edges"], sha, h.hexdigest(), nb[0], v, round(time.time() - t0, 1), c["args"]]
    out = H + "/cases.csv"; new = not os.path.exists(out)
    with open(out, "a", newline="") as o:
        w = csv.writer(o, lineterminator="\n")
        if new: w.writerow(F)
        w.writerow(r)
    print(r, flush=True)

for c in json.load(open(H + "/cases.json")):
    if len(sys.argv) < 3 or c["case"] in sys.argv[2:]: one(c)
