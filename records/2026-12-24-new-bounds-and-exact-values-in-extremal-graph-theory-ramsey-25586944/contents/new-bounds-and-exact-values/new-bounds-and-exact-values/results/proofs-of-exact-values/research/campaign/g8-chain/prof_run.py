#!/usr/bin/env python3
"""Close cells with g8-theory's profile method (theory/*.py = unchanged copies of claude/exact-g8-theory 8036589), from bounds proved in the chain only.
prof_run.py WORK CELL [CELL ...] [--jobs 4] [--t1 60] [--to 1800] [--steps 9] [--allow-unpinned]
One bound at a time: K = proved bound, all profiles (shortest list), each CNF -> cadical -> cake_lpr; a profile that times out at t1 is split by the degrees of the
outside rows.  Every bound that is read is recorded in `assumes`.  A finished step is one line of theory/implications.jsonl, which chain.py re-checks."""
import argparse, csv, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + "/theory", H]
import climb, penc, prof
climb.CAD, climb.CAKE = [os.path.abspath(H + "/../../f42-work/bin/" + x) for x in ("cadical", "cake_lpr")]
class Rec:
    def __init__(s, V): s.V = V; s.used = {}
    def __call__(s, m, n):
        if min(m, n) <= 0: return 0
        k = (min(m, n), max(m, n)); s.used[k] = s.V[k]; return s.V[k]
def job(a):
    V, z, p, mode, rows, TO = a; U = Rec(V); r = climb.certify(*penc.build(*z, p, U, mode, rows), TO); r["profile"] = p
    if rows is not None: r["rows"] = rows
    return r, U.used
def main():
    import chain as C, adapters as A
    ap = argparse.ArgumentParser(); ap.add_argument("work"); ap.add_argument("cells", nargs="+"); ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--t1", type=int, default=60); ap.add_argument("--to", type=int, default=1800); ap.add_argument("--steps", type=int, default=9); ap.add_argument("--assume-table", action="store_true", help="use table values of smaller cells as inputs; they are recorded in `assumes`, so the line is an implication until they are proved"); ap.add_argument("--allow-unpinned", action="store_true"); a = ap.parse_args()
    where = {d: p for p in [a.work + "/" + x for x in sorted(os.listdir(a.work))] for d in os.listdir(p + "/research/campaign")}; base = C.load(where)
    T = {C.key(int(r["m"]), int(r["n"])): int(r["ex"]) for r in csv.DictReader(open(C.REPO + "/" + C.RES[0] + "/exact_table.csv"))}; L = C.lower({**C.known(where["g8-a"] + "/research/campaign/g8-a/lb.json"), **T})
    with ProcessPoolExecutor(a.jobs) as ex:
        for c in a.cells:
            m, n = map(int, c.split(","))
            for _ in range(a.steps):
                I = C.set_ref(base + C.local()); V, why = C.solve([i for i in I if i["ref"] or a.allow_unpinned or i["src"].startswith("g8-chain")], T); K = V[m, n]; assert not A.defects, A.defects
                if a.assume_table:
                    B = climb.Bounds([(*k, min(v, T.get(k, v))) for k, v in V.items() if sum(k) < m + n and k[1] <= 40]); mine = [r["ub"] for r in map(json.loads, open(H + "/theory/implications.jsonl")) if (r["m"], r["n"]) == (m, n)] if os.path.exists(H + "/theory/implications.jsonl") else []
                    K = min([K, B(m, n)] + mine); V = {**V, **{k: B(*k) for k in V if sum(k) < m + n and k[1] <= 40}}
                if K <= L[m, n]: print((m, n), "at the best known graph,", K, flush=True); break
                sm = {k: v for k, v in V.items() if sum(k) < m + n}; U = Rec(sm); cv = climb.covers(m, n, K, U, 60)
                if not cv: print((m, n), K, "no profile list in time", flush=True); break
                _, side, mode, z, w, P = cv[0]; use = dict(U.used); t = time.time(); res = []; bad = None; print((m, n), "K=%d" % K, side + mode, "min", z[3:], len(P), "profiles", flush=True)
                todo = {ex.submit(job, (sm, z, p, mode, None, a.t1)) for p in P}
                while todo and not bad:
                    dn, todo = wait(todo, return_when=FIRST_COMPLETED)
                    for f in dn:
                        r, u = f.result(); use.update(u)
                        if r["status"] == "TO" and "rows" not in r:
                            U = Rec(sm); q = prof.row_splits(*z, U, mode, r["profile"]); use.update(U.used); print("   split", r["profile"], len(q), "%.0fs" % (time.time() - t), flush=True); todo |= {ex.submit(job, (sm, z, r["profile"], mode, s, a.to)) for s in q}; continue
                        res.append(r); r.pop("model", None)
                        if r.get("verdict") != A.OK: bad = r
                if bad: [f.cancel() for f in todo]; print("   STOP", bad["status"], bad["profile"], bad.get("rows"), flush=True); break
                with open(H + "/theory/implications.jsonl", "a") as o: o.write(json.dumps(dict(m=m, n=n, ub=K - 1, side=side, mode=mode, w=w, amin=z[3], bmin=z[4], assumes=sorted([*k, v] for k, v in use.items()), profiles=sorted(res, key=lambda r: (r["profile"], r.get("rows", ())), reverse=True))) + "\n")
                print("   (%d,%d) <= %d: %d CNFs, %.0f s wall, %.0f s solver" % (m, n, K - 1, len(res), time.time() - t, sum(r["seconds"] for r in res)), flush=True)
if __name__ == "__main__": main()
