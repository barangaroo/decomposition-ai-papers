#!/usr/bin/env python3
"""relines.py T BASE.json CELL.pkl CASES.jsonl LINES.json OUT.csv WORK [NPROC]     like g10-b's recases.py, for an explicit list of line numbers, in the order given.
Columns of OUT.csv as there: line, ok, rc, CNF hash equal, proof hash equal, seconds, verdict.  The CNF hash is compared before solving; a difference is not solved.
Restart skips only lines with ok = 1.  Exit 0 only if every line of LINES.json is ok."""
import sys, os, json, hashlib, pickle, time; T, BASE, PK, CASES, LINES, OUT, W = sys.argv[1:8]; NP = int((sys.argv[8:9] or [4])[0]); sys.path.insert(0, T); import local, split
from multiprocessing import Pool
def run(n):
    r = R[n]; s = split.case(S, r["choices"])
    if hashlib.sha256(local.encode(s)).hexdigest() != r["cnf_sha"]: return n, "%d,0,-1,0,0,0,CNF HASH DIFFERS\n" % n
    q = local.certify(s, 900, W, heap=1500); ok = q["rc"] == 20 and q["verdict"] == split.LINE and q["cnf_sha"] == r["cnf_sha"]
    return n, "%d,%d,%d,1,%d,%s,%s\n" % (n, ok, q["rc"], q["proof_sha"] == r["proof_sha"], q["seconds"], q["verdict"][:40].replace("\n", " "))
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); R = [json.loads(x) for x in open(CASES)]; I, = {r["config"] for r in R}; k, = {r["after"] for r in R}; root, = {r["root_sha"] for r in R}
    c = pickle.load(open(PK, "rb")); P = json.load(open(BASE))["sat"]; S = c.spec(I, c.live({x["config"] for x in P[:k]})); assert hashlib.sha256(local.encode(S)).hexdigest() == root, "root CNF"
    want = json.load(open(LINES)); assert want and len(set(want)) == len(want); good = lambda: {int(x.split(",")[0]) for x in open(OUT) if x.split(",")[1] == "1"} if os.path.exists(OUT) else set()
    D = good(); todo = [n for n in want if n not in D]; print(time.strftime("%T"), len(want), "lines,", len(todo), "to do", flush=True)
    with Pool(NP) as Q, open(OUT, "a") as g:
        for m, (n, l) in enumerate(Q.imap_unordered(run, todo), 1):
            g.write(l); g.flush()
            if l.split(",")[1] != "1" or m % 50 == 0: print(time.strftime("%T"), m, "of", len(todo), "" if l.split(",")[1] == "1" else "NOT OK " + l.strip(), flush=True)
    D = good(); left = [n for n in want if n not in D]; print("RESULT:", len(want) - len(left), "of", len(want), "lines ok, open", left[:20]); sys.exit(bool(left))
