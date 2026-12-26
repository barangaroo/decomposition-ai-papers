#!/usr/bin/env python3
"""rerun_leaves.py T BASE.json CELL.pkl RECORD.json CONFIG POSITIONS.json LEDGER.jsonl WORK [NPROC] [TL]    second run of leaves of a split root.
POSITIONS.json: list of positions in the leaves list of that root.  Each leaf CNF is rebuilt from the record's base and choices and its sha256 compared BEFORE solving
(a difference is a failure and is not solved); then cadical + cake_lpr.  Resumable: positions that are ok in LEDGER are skipped.  Exit 0 only if all positions are ok."""
import sys, os, json, hashlib, pickle, time; T, BASE, PK, REC, I, POS, LED, W = sys.argv[1:9]; NP = int((sys.argv[9:10] or [4])[0]); TL = int((sys.argv[10:11] or [3600])[0])
sys.path.insert(0, T); import local, split
from multiprocessing import Pool
def one(i):
    x = Y[i]; s = split.case(S, x["choices"]); h = hashlib.sha256(local.encode(s)).hexdigest(); o = dict(position=i, config=int(I), choices=x["choices"], cnf_sha=h)
    if h != x["cnf_sha"]: return dict(o, verdict="CNF HASH DIFFERS", ok=False)
    os.makedirs(W, exist_ok=True); q = local.certify(s, TL, W, heap=1500)
    return dict(o, rc=q["rc"], verdict=q["verdict"], proof_sha=q["proof_sha"], proof_bytes=q["proof_bytes"], seconds=q["seconds"], same_proof=q["proof_sha"] == x["proof_sha"],
                ok=q["rc"] == 20 and q["verdict"] == "s VERIFIED UNSAT" and q["cnf_sha"] == h)
if __name__ == "__main__":
    r = json.load(open(REC)); e, = [x for x in r["sat"] if x["config"] == int(I) and x["side"] == 0]; Y = e["leaves"]; b = json.load(open(BASE))["sat"]; assert len(b) == e["after"]
    c = pickle.load(open(PK, "rb")); S = c.spec(int(I), c.live({x["config"] for x in b})); assert hashlib.sha256(local.encode(S)).hexdigest() == e["cnf_sha"], "root CNF"
    want = json.load(open(POS)); assert want and len(set(want)) == len(want) and all(0 <= i < len(Y) for i in want)
    rd = lambda: {x["position"]: x for x in map(json.loads, open(LED)) if x["ok"] and x["cnf_sha"] == Y[x["position"]]["cnf_sha"]} if os.path.exists(LED) else {}
    D = rd(); todo = [i for i in want if i not in D]; print(len(want), "leaves,", len(todo), "to do", flush=True); t = time.time()
    with Pool(NP) as P, open(LED, "a") as g:
        for k, x in enumerate(P.imap_unordered(one, todo), 1):
            g.write(json.dumps(x) + "\n"); g.flush()
            if not x["ok"] or k % 100 == 0: print("%6.0fs %d/%d %s" % (time.time() - t, k, len(todo), "" if x["ok"] else "NOT OK %d %s" % (x["position"], x["verdict"])), flush=True)
    D = rd(); left = [i for i in want if i not in D]; print("RESULT: %d of %d verified again, identical proof %d, open %s" % (len(want) - len(left), len(want), sum(D[i]["same_proof"] for i in want if i in D), left[:20])); sys.exit(bool(left))
