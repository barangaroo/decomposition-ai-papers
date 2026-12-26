#!/usr/bin/env python3
"""Second run of every CNF in cnfs2731.csv: regenerate it, compare the sha256, solve (cadical) and check (cake_lpr) again.  Resumable.

rerun2731.py PLANDIR WORK LEDGER.jsonl [--jobs=4] [--tl=7200] [--heap=2000] [--limit=N] [--profile=2:11,3:20] [--rows=I,J,..] [--status]
  PLANDIR  research/campaign/g10-plan of claude/exact-g8-a 5ed4875, with enc and pair_enc compiled
  LEDGER   one JSON line per finished CNF; a CNF that is verified there is skipped, a failed one is tried again
  --heap   MB for each cake_lpr; jobs * heap must fit in memory        --rows  line numbers of cnfs2731.csv, first data line = 1
The CNFs come from the record files (bounds, roots, order), not from the CSV; the CSV is the list that must be covered.
A CNF whose hash differs is not solved: it is written with verdict "CNF HASH DIFFERS" and counts as a failure.
Exit 0 only if EVERY line of cnfs2731.csv (or of --profile / --rows) is verified in LEDGER."""
import csv, hashlib, json, os, sys, time
D, W, LED = sys.argv[1:4]; o = dict((a[2:].split("=") + ["1"])[:2] for a in sys.argv[4:]); S = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, S); sys.argv = [sys.argv[0], D, W]
import verify2731 as V  # noqa: E402
from multiprocessing import Pool
fmt = lambda p: " ".join("%d:%d" % x for x in V.norm(p or {}))
_c = {}


def one(j):
    kind, f, r, k, dead, q, row = j; key = (f, fmt(r["profile"]), fmt(r.get("rprofile")))
    if _c.get("key") != key:
        _c.clear(); U = {}
        for x, y, v in r["assumes"]: U[x, y] = U[y, x] = v
        p = dict(V.norm(r["profile"]))
        _c.update(key=key, live={}, c=V.H.PCell(V.M, V.N, V.E, U, p) if kind == "hybrid" else V.Q.RCell(V.M, V.N, V.E, U, p, dict(V.norm(r["rprofile"]))))
    if k not in _c["live"]: _c["live"].clear(); _c["live"][k] = _c["c"].live(set(dead))
    s = V.cnf(kind, _c["c"].spec(q["config"], _c["live"][k])); h = hashlib.sha256(s).hexdigest()
    out = dict(row=row, file=f, column_profile=key[1], row_profile=key[2], root_config=q["config"], after=k, cnf_sha256=h)
    if h != q["cnf_sha"]: return dict(out, verdict="CNF HASH DIFFERS", expected=q["cnf_sha"], ok=False)
    w = "%s/%d" % (W, os.getpid()); os.makedirs(w, exist_ok=True); V.L.encode = lambda _: s
    x = V.L.certify(None, int(o.get("tl", 7200)), w, "r", int(o.get("heap", 2000)))
    return dict(out, rc=x["rc"], verdict=x["verdict"], seconds=x["seconds"], proof_sha256=x["proof_sha"], proof_bytes=x["proof_bytes"],
                same_proof=x["proof_sha"] == q.get("proof_sha"), ok=x["rc"] == 20 and x["verdict"] == "s VERIFIED UNSAT" and x["cnf_sha"] == h)


def main():
    rows = [dict(x, row=i) for i, x in enumerate(csv.DictReader(open(S + "/cnfs2731.csv")), 1)]
    if "profile" in o: rows = [x for x in rows if x["column_profile"] == o["profile"].replace(",", " ")]
    if "rows" in o: z = set(map(int, o["rows"].split(","))); rows = [x for x in rows if x["row"] in z]
    assert rows, "nothing picked"
    read = lambda: {x["cnf_sha256"] for x in map(json.loads, open(LED)) if x["ok"]} if os.path.exists(LED) else set()
    done = read(); J = {}
    for kind, f, r in V.records():
        if kind == "hybrid":
            seq = []
            for st in r["steps"]: k = len(seq); seq += [(k, q) for q in st["refuted"]]
        else: seq = [(q["after"], q) for q in r["refuted"]]
        for k, q in seq: J[f, fmt(r["profile"]), fmt(r.get("rprofile")), q["config"]] = (kind, f, r, k, [x[1]["config"] for x in seq[:k]], q)
    todo = []
    for x in rows:
        j = J[x["file"], x["column_profile"], x["row_profile"], int(x["root_config"])]      # KeyError: a line without a record
        assert j[5]["cnf_sha"] == x["cnf_sha256"] and j[3] == int(x["after"]), ("CSV and record differ", x["row"])
        if x["cnf_sha256"] not in done: todo.append((*j, x["row"]))
    print("%d CNFs, %d verified before, %d to do" % (len(rows), len(rows) - len(todo), len(todo)), flush=True)
    if "limit" in o: todo = todo[:int(o["limit"])]
    if "status" not in o and todo:
        t0 = time.time(); os.makedirs(W, exist_ok=True)
        with Pool(int(o.get("jobs", 4))) as P, open(LED, "a") as g:
            for i, x in enumerate(P.imap_unordered(one, todo, 1), 1):
                g.write(json.dumps(x) + "\n"); g.flush()
                if not x["ok"] or i % 25 == 0 or i == len(todo): print("%6.0fs %d/%d %s line %d %s" % (time.time() - t0, i, len(todo), "ok" if x["ok"] else "FAILED", x["row"], x["verdict"]), flush=True)
    done = read(); left = [x["row"] for x in rows if x["cnf_sha256"] not in done]
    print("RESULT: %d of %d CNFs verified a second time%s" % (len(rows) - len(left), len(rows), "" if not left else "; open lines " + " ".join(map(str, left[:20]))))
    sys.exit(bool(left))


if __name__ == "__main__": main()
