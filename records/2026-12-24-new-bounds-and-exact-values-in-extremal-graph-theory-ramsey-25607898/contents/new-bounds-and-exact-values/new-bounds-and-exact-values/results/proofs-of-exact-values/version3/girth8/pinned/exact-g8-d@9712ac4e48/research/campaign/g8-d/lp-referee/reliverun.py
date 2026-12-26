#!/usr/bin/env python3
"""Second run of the CNFs of a live-type proof made by the audit's liverun.py.   cd audit/lp-referee; reliverun.py DIR m n e PAIR LEDGER JOBS LIMIT OUT.csv
Steps and states come from live_m_n_e_PAIR.json, replayed by the audit's liveown.py; each CNF is made again, solved again (cadical, cake_lpr) and compared with the ledger: CNF hash and proof hash."""
import os, sys
D, m0_, n0_, e0_, K_, LED, J_, LIM_, OUT = sys.argv[1:10]; P0 = os.path.abspath("liveown.py"); src = open(P0).read(); __file__ = P0; sys.argv = ["liveown.py", D, m0_, n0_, e0_, K_, ".", "1", "0"]
exec(src[:src.index("if int(AA[8]):")]); led = {(r[0], r[1], int(r[2])): r for r in (l.strip().split(";") for l in open(LED)) if r[6] == "s VERIFIED UNSAT"}; import threading; LK = threading.Lock(); bad = 0
def go(q):
    v, k, K = q
    with LK: F = cnf_own(K, v)
    return v, k, drive.solve(F, int(LIM_))
with ThreadPoolExecutor(int(J_)) as ex, open(OUT, "w") as o:
    for v, k, r in ex.map(go, todo):
        w = led[(*v, k)]; ok = r["status"] == "UNSAT" and r["verdict"] == "s VERIFIED UNSAT" and r["cnf_sha"] == w[3] and r["proof_sha"] == w[4]; bad += not ok; print(*v, k, r["status"], r.get("verdict"), "equal" if ok else "DIFFERENT", r["solve_s"], flush=True); o.write(";".join(map(str, [*v, k, r["cnf_sha"], r["proof_sha"], r["proof_bytes"], r["verdict"], r["solve_s"]])) + "\n")
print("CNFs", len(todo), "not reproduced", bad)
