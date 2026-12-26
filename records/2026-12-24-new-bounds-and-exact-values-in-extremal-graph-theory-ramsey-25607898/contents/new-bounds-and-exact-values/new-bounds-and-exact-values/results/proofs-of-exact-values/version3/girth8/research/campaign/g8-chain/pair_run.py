#!/usr/bin/env python3
"""Close cells with the refereed degree-pair method, using STRICTLY proved inputs only.
pair_run.py WORK SCRATCH [--jobs 4] [--timeout 900] [--max 5000] [--skip m,n ...]
Loop: solve the chain on refereed ledgers (WORK = --work directory of chain.py) plus pairs/*.csv; among the missing refutations take the first, in
order of m+n, whose cell is stuck at exactly e = bound and whose surviving pair list (F1-F3 with the proved bounds) has at most --max entries; refute
every pair (encode_loc.py --rows, cadical --lrat, proof hashed and streamed into cake_lpr); append to pairs/pairs_m_n_e.csv; write the bounds used to
pairs/inputs_m_n_e.csv.  chain.py recomputes the pair list from what is proved, so nothing here has to be trusted except the CSV records."""
from collections import Counter
import argparse, csv, hashlib, os, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor
import chain as C, adapters as A
H = C.H; B = os.path.abspath(H + "/../../f42-work/bin"); fmt = lambda t: ",".join("%dx%d" % p for p in reversed(t))
def certify(m, n, D, R, tmp, TO):
    b = tempfile.mktemp(dir=tmp); cnf, f1, f2 = b + ".cnf", b + ".1", b + ".2"
    subprocess.run([sys.executable, H + "/encode_loc.py", str(m), str(n), D, cnf, "--rows", R], check=True); sha = hashlib.sha256(open(cnf, "rb").read()).hexdigest()
    os.mkfifo(f1); os.mkfifo(f2); t0 = time.time()
    ck = subprocess.Popen([B + "/cake_lpr", "--CML_HEAP_SIZE=1800", "--CML_STACK_SIZE=300", cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    so = subprocess.Popen([B + "/cadical", "-q", "-t", str(TO), "--lrat", "--binary=false", cnf, f1], stdout=open(b + ".out", "w")); h = hashlib.sha256(); nb = 0; err = ""
    try:
        with open(f1, "rb") as a, open(f2, "wb") as o:
            while x := a.read(1 << 20): h.update(x); nb += len(x); o.write(x)
    except BrokenPipeError: err = " pipe"; so.kill()
    rc = so.wait(); out = ck.communicate()[0].strip().splitlines(); v = out[-1] if out else ""
    model = [int(x) for l in open(b + ".out") if l[0] == "v" for x in l[1:].split()] if rc == 10 else None
    for f in (cnf, f1, f2, b + ".out"): os.remove(f)
    if model: return [m, n, [sum(1 << j for j in range(n) if i * n + j + 1 in set(model[:m * n])) for i in range(m)]]
    return [sha, h.hexdigest(), nb, v if rc == 20 and ck.returncode == 0 and v == A.OK and not err else "NOT CERTIFIED solver_rc=%d%s" % (rc, err), "%.1f" % (time.time() - t0)]
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("work"); ap.add_argument("scratch"); ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--timeout", type=int, default=900); ap.add_argument("--max", type=int, default=5000); ap.add_argument("--cells", nargs="*", default=[], help="only these cells, one bound at a time down to the best known graph"); ap.add_argument("--skip", nargs="*", default=[]); a = ap.parse_args()
    os.makedirs(H + "/pairs", exist_ok=True); os.makedirs(a.scratch, exist_ok=True); skip = {tuple(map(int, s.split(","))) for s in a.skip}
    where = {d: p for p in [a.work + "/" + x for x in sorted(os.listdir(a.work))] for d in os.listdir(p + "/research/campaign")}; base = [i for i in C.set_ref(C.load(where)) if i["ref"]]; assert not A.defects, A.defects
    LB = where["g8-a"] + "/research/campaign/g8-a/lb.json"; T = {C.key(int(r["m"]), int(r["n"])): int(r["ex"]) for r in csv.DictReader(open(C.REPO + "/" + C.RES[0] + "/exact_table.csv"))}; L = C.lower({**C.known(LB), **T})
    while True:
        V, _ = C.solve(base + C.local(), T); BL = C.blockers(V, L, T); U = lambda x, y: V[C.key(x, y)] if min(x, y) > 0 else 0; job = None
        cnt = Counter(j for q in BL.values() for j in q)
        todo_ = [(*c, V[c]) for c in [tuple(map(int, x.split(','))) for x in a.cells] if V[c] > L[c]] if a.cells else None
        for m, n, e in todo_ if todo_ is not None else sorted(cnt, key=lambda j: (-cnt[j], j[0] + j[1], j)):
            if (m, n) in skip or V[m, n] != e: continue
            s = C.survivors(m, n, e, U, 3 * 10 ** 6)
            if s is None or len(s) > a.max: print("too many pairs", (m, n, e), None if s is None else len(s), flush=True); continue
            job = m, n, e; break
        print("proved %d of %d; next %s (blocks %d, %s pairs)" % (sum(V[c] == T[c] for c in T), len(T), job, cnt[job] if job else 0, len(s) if job else 0), flush=True)
        if not job: return
        p = H + "/pairs/pairs_%d_%d_%d.csv" % job; new = not os.path.exists(p); done = {r["type"] for r in A.rows(p) if A.good(r["cnf_sha"], r["proof_sha"], r["verdict"])}
        with open(H + "/pairs/inputs_%d_%d_%d.csv" % job, "w") as f: f.write("m,n,bound\n" + "".join("%d,%d,%d\n" % (*k, V[k]) for k in sorted({C.key(m - x, n - y) for x in range(5) for y in range(5) if x + y})))
        todo = [(fmt(D), fmt(R)) for D, R in s if fmt(D) + "|" + fmt(R) not in done]; t0 = time.time(); lock = threading.Lock(); bad = []
        f = open(p, "a", newline=""); w = csv.writer(f, lineterminator="\n")
        if new: w.writerow("type,cnf_sha,proof_sha,proof_bytes,verdict,seconds".split(","))
        sat = []
        def go(q):
            if sat: return
            r = certify(m, n, *q, a.scratch, a.timeout)
            with lock:
                if len(r) == 3:
                    if not sat: sat.append(r); open(H + "/pairs/lower.csv", "a").write("%d,%d,%d,%s\n" % (m, n, e, " ".join("%x" % x for x in r[2])))
                elif r[3] == A.OK: w.writerow(["|".join(q)] + r); f.flush()
                else: bad.append(q); print("  HARD", job, q, r[3], r[4], flush=True)
        with ThreadPoolExecutor(a.jobs) as ex: list(ex.map(go, todo))
        f.close()
        if sat:
            os.remove(p); os.remove(H + "/pairs/inputs_%d_%d_%d.csv" % job); assert C.graph_ok(*sat[0], e) and (m, n) not in T, "GRAPH ABOVE THE TABLE VALUE %s" % (job,)
            L = C.lower({**C.known(LB), **T}); print("  %s: a graph exists, so ex(%d,%d) = %d" % (job, m, n, e), flush=True); continue
        print("  %s: %d pairs, %d not certified, %.0f s" % (job, len(s), len(bad), time.time() - t0), flush=True)
        if bad: skip.add((m, n))
if __name__ == "__main__": main()
