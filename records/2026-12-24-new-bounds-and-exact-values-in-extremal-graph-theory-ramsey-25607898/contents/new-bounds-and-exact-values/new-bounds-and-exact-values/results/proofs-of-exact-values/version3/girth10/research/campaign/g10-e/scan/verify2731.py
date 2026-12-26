#!/usr/bin/env python3
"""One command that checks the implication ex(27,31) <= 81 (no graph with 27 rows, 31 columns, 82 edges, girth >= 10).

verify2731.py PLANDIR WORK [--rerun=N|all] [--seed=S] [--jobs=J] [--maxsec=T] [--known=FILE] [--profile=2:11,3:20]
  PLANDIR  research/campaign/g10-plan of claude/exact-g8-a 5ed4875, with enc and pair_enc compiled
  --rerun  solve that many stored refutations again (only those with recorded seconds <= T if given) with cadical + cake_lpr
  --known  JSON list of [a, b, ex] of cells proved elsewhere (default inputs2731.json); used only for step 4
Steps: 1 the lists of column profiles and, for pairs, of row profiles are complete (own enumeration, not plan.py); 2 every record: configurations rebuilt from the
recorded bounds, order of refutations not circular, every refuted root live when refuted, CNF sha256 reproduced; 3 the final LP
certificate, in exact integers; 4 which recorded bounds are not covered by proved cells.  Exit 0 only if 1-3 pass and no profile is missing;
step 4 is reported, and decides whether the result is unconditional."""
import csv, hashlib, json, os, random, subprocess, sys, time
D, W = sys.argv[1], sys.argv[2]; o = dict((a[2:].split("=") + ["1"])[:2] for a in sys.argv[3:])
os.makedirs(W, exist_ok=True); sys.path.insert(0, D)
import th_local as L, hybrid as H, pairs as Q  # noqa: E402
from multiprocessing import Pool
S = os.path.dirname(os.path.abspath(__file__)); M, N, E = 27, 31, 82
ENC = {"hybrid": os.path.join(D, "enc"), "pairs": os.path.join(D, "pair_enc")}
cnf = lambda kind, spec: subprocess.run([ENC[kind]], input=spec.encode(), capture_output=True, check=True).stdout
norm = lambda p: tuple(sorted((int(a), int(b)) for a, b in dict(p).items()))


def records():
    out = []
    for kind, f in (("hybrid", "hybrid_g10e.jsonl"), ("pairs", "ledger2731/pairs_g10a.jsonl"), ("pairs", "ledger2731/pairs.jsonl"), ("pairs", "ledger2731/pairs_g10b.jsonl"),
                    ("pairs", "ledger2731/pairs_g8a.jsonl"), ("pairs", "ledger2731/pairs_g10theory.jsonl")):
        if os.path.exists(S + "/" + f):
            for l in open(S + "/" + f):
                r = json.loads(l)
                if (r["m"], r["n"], r["e"]) == (M, N, E): out.append((kind, f, r))
    return out


def multisets(total, k, lo):
    if k == 0:
        if total == 0: yield ()
        return
    for d in range(lo, total // k + 1):
        for r in multisets(total - d, k - 1, d): yield (d,) + r


def profile_list(U, M=M, N=N):
    """own version of P1, P2 of g8-a's README.  U: the weakest bounds used by any record"""
    cm, rm = E - U(M, N - 1), E - U(M - 1, N); assert cm >= 1 and rm >= 1; keep = []; n = 0
    for a in multisets(E, N, cm):
        n += 1
        if a[-1] > M: continue
        if any(sum(a[:k]) < E - U(M, N - k) for k in range(1, N - 1)): continue
        Wt, Qt = sum(c * (c - 1) for c in a), sum(c * (c - 1) ** 2 for c in a); lows = []; b = a[::-1]; base = (rm - 1) * (cm - 1)
        for j in range(1, N + 1):                       # the j largest columns cover >= sum - j(j-1)/2 rows, each with w >= size - 1 + base
            cov = min(M, sum(b[:j]) - j * (j - 1) // 2)
            while len(lows) < cov: lows.append(b[j - 1] - 1 + base)
        lows += [rm * (cm - 1)] * (M - len(lows)); lows = lows[:M]
        if sum(lows) > Wt: continue
        w = list(lows)
        for _ in range(Wt - sum(w)): w[w.index(min(w))] += 1
        if M + Wt + sum(x * x for x in w) - Qt > M * M: continue
        keep.append(norm({k: a.count(k) for k in set(a)}))
    return n, keep


def farkas(c, lv, r, prof):
    fk = r["farkas"]
    if isinstance(fk, str): return not lv
    if r.get("rprofile"):                               # row degrees fixed: one multiplier per row degree and per column size
        rp = dict(norm(r["rprofile"])); DD, K = sorted(rp), sorted(prof); zr, zc = fk["rows"], fk["cols"]
        d = {(t, (k, j)): v for t, k, j, v in fk["delta"]}
        if len(zr) != len(DD) or len(zc) != len(K) or not all(type(v) is int for v in [*zr, *zc, *d.values()]): return False
        for i in lv:
            t, ch, _ = c.cf[i]
            if zr[DD.index(c.ty[t][0])] + sum(d.get((t, q), 0) for q in ch) > 0: return False
        for q in {q for i in lv for q in c.cf[i][1]}:
            if zc[K.index(q[0])] - sum(d.get((t, q), 0) for t in c.members(q)) > 0: return False
        return sum(z * rp[x] for z, x in zip(zr, DD)) + sum(z * prof[k] for z, k in zip(zc, K)) > 0
    K = sorted(prof); d = {(t, (k, j)): v for t, k, j, v in fk["delta"]}; z = fk["base"]
    if len(z) != 1 + len(K) or not all(type(v) is int for v in [*z, *d.values()]): return False
    for i in lv:
        t, ch, _ = c.cf[i]
        if z[0] + sum(d.get((t, q), 0) for q in ch) > 0: return False
    for q in {q for i in lv for q in c.cf[i][1]}:
        if z[1 + K.index(q[0])] - sum(d.get((t, q), 0) for t in c.members(q)) > 0: return False
    return z[0] * M + sum(z[1 + i] * prof[k] for i, k in enumerate(K)) > 0


def check(a):
    kind, f, r = a; t0 = time.time(); prof = dict(norm(r["profile"])); U = {}
    for x, y, v in r["assumes"]: U[x, y] = U[y, x] = v
    c = (H.PCell(M, N, E, U, prof) if kind == "hybrid" else Q.RCell(M, N, E, U, prof, dict(norm(r["rprofile"])))); bad = []; jobs = []
    if len(c.cf) != r["configs"]: bad.append("configs %d != %d" % (len(c.cf), r["configs"]))
    if kind == "hybrid":
        seq = []
        for st in r["steps"]: k = len(seq); seq += [(k, q) for q in st["refuted"]]
    else: seq = [(q["after"], q) for q in r["refuted"]]
    dead, lives = set(), {}
    need = {k for k, _ in seq} | {len(seq)}
    for i in range(len(seq) + 1):
        if i in need: lives[i] = c.live(set(dead))
        if i < len(seq): dead.add(seq[i][1]["config"])
    if len(dead) != len(seq): bad.append("root refuted twice")
    for i, (k, q) in enumerate(seq):
        if not 0 <= k <= i: bad.append("circular order"); continue
        if q["verdict"] != "s VERIFIED UNSAT" or q["rc"] != 20: bad.append("verdict")
        if q["config"] not in set(lives[k]): bad.append("root %d not live" % q["config"]); continue
        s = cnf(kind, c.spec(q["config"], lives[k]))
        if hashlib.sha256(s).hexdigest() != q["cnf_sha"]: bad.append("CNF hash of root %d" % q["config"])
        jobs.append((kind, prof, dict(norm(r.get("rprofile") or {})), r["assumes"], k, sorted(x[1]["config"] for x in seq[:k]), q))
    lv = lives[len(seq)]
    if len(lv) != r["final_live"]: bad.append("final live")
    if not farkas(c, lv, r, prof): bad.append("certificate")
    return kind, f, (norm(prof), norm(r.get("rprofile") or {})), len(c.cf), len(seq), bad, jobs, time.time() - t0


_c = {}


def rerun(j):
    kind, prof, rp, ass, k, dead, q = j; key = (kind, norm(prof), norm(rp))
    if key not in _c:
        U = {}
        for x, y, v in ass: U[x, y] = U[y, x] = v
        _c.clear(); _c[key] = H.PCell(M, N, E, U, prof) if kind == "hybrid" else Q.RCell(M, N, E, U, prof, rp)
    c = _c[key]; L.encode = lambda s: cnf(kind, s); w = "%s/%d" % (W, os.getpid()); os.makedirs(w, exist_ok=True)
    x = L.certify(c.spec(q["config"], c.live(set(dead))), 7200, w, "r", 2000)
    return x["rc"] == 20 and x["verdict"] == "s VERIFIED UNSAT" and x["cnf_sha"] == q["cnf_sha"], x["proof_sha"] == q["proof_sha"], q["config"], x["seconds"]


def main():
    R = records()
    if "profile" in o: R = [r for r in R if norm(r[2]["profile"]) == norm(dict(map(int, x.split(":")) for x in o["profile"].split(",")))]
    J = int(o.get("jobs", 1)); fail = 0; weak = {}
    for _, _, r in R:
        for a, b, v in r["assumes"]: weak[a, b] = max(v, weak.get((a, b), 0))
    kn = {(a, b): v for a, b, v in json.load(open(o.get("known", S + "/inputs2731.json")))}
    C = {}
    for t in range(2, M + N + 1):                       # deletion closure of the proved cells
        for a in range(1, t // 2 + 1):
            b = t - a; z = [a * b if a > 2 else b if a == 1 else b + 1]
            if (a, b) in kn: z.append(kn[a, b])
            if a > 1:
                for x, u in ((b, C[a, b - 1] if b > a else C[a - 1, b]), (a, C[a - 1, b])): z.append(u * x // (x - 1))
            C[a, b] = min(z)
    U = lambda a, b: weak.get((min(a, b), max(a, b)), C[min(a, b), max(a, b)])     # a bound no record read: from proved cells only
    n, keep = profile_list(U); have = [norm(r["profile"]) for _, _, r in R if not r.get("rprofile")]
    pr = {}
    for _, _, r in R:
        if r.get("rprofile"): pr.setdefault(norm(r["profile"]), set()).add(norm(r["rprofile"]))
    if pr:                                              # a column profile is also refuted if its pair with EVERY row profile is
        nr, rk = profile_list(U, N, M); print("   row profiles: %d multisets of 27 row degrees; %d survive" % (nr, len(rk)))
        for p, g in pr.items():
            ms = [x for x in rk if x not in g]; print("   pairs of", " ".join("%d^%d" % x for x in p), "with row profiles: records %d, missing %d, not on the list %d" % (len(g), len(ms), len(g - set(rk))), ms[:8])
            if not ms and p not in have: have.append(p)
    miss = [p for p in keep if p not in have]
    print("1. %d multisets of 31 column sizes with sum 82; %d survive P1 and P2; records %d; missing: %s; extra: %s" % (n, len(keep), len(have), miss or "none", [p for p in have if p not in keep] or "none"), flush=True)
    jobs = []
    with Pool(J) as P:
        for kind, f, p, nc, ns, bad, jb, t in P.imap_unordered(check, R, 1):
            if not p[1] or bad or ns: print("2-3.", kind, " | ".join(" ".join("%d^%d" % x for x in y) for y in p if y), "configurations", nc, "refutations", ns, "OK" if not bad else "BAD %s" % bad[:3], "%.0fs" % t, flush=True); fail += bool(bad); jobs += jb
        tot = len(jobs)
        if o.get("rerun", "0") != "0":
            pool = [x for x in jobs if x[6]["seconds"] <= float(o.get("maxsec", 1e9))]
            if o["rerun"] != "all": random.seed(int(o.get("seed", 0))); pool = random.sample(pool, min(int(o["rerun"]), len(pool)))
            pool.sort(key=lambda x: (x[0], norm(x[1]), norm(x[2]))); g = s = 0
            for ok, same, cfg, sec in P.imap_unordered(rerun, pool, 1):
                g += ok; s += same
                if not ok: print("   RERUN FAILED", cfg, sec, flush=True)
            print("   rerun: %d of %d refutations; verified again %d, identical proof %d" % (len(pool), tot, g, s), flush=True); fail += g != len(pool)
    open_ = sorted((a, b, v) for (a, b), v in {k: min(r2[2] for _, _, r in R for r2 in r["assumes"] if (r2[0], r2[1]) == k) for k in weak}.items() if C[a, b] > v)
    print("4. bounds read: %d; not covered by proved cells and deletion: %s" % (len(weak), " ".join("(%d,%d)<=%d" % x for x in open_) or "none"))
    good = not fail and not miss and "profile" not in o
    print("RESULT:", ("ex(27,31) <= 81 " + ("follows from the proved cells listed" if not open_ else "holds IF the open bounds of step 4 hold")) if good else "NOT established (failures %d, missing profiles %d)" % (fail, len(miss)))
    sys.exit(not good)


if __name__ == "__main__":
    main()
