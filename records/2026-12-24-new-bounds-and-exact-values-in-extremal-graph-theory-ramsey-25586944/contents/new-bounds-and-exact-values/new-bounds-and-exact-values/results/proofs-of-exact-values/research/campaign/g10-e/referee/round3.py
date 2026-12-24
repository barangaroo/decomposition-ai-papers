"""round3.py m n ex: own check of one certified.csv row (imports nothing from the project): witness, profile list, split trees, totals, citation trace."""
import csv, glob, hashlib, itertools, os, re, sys
G = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")); R10 = os.path.join(G, "..", "..", "results", "bipartite-girth10-rect")
m, n, ex = map(int, sys.argv[1:4]); E = ex + 1; OK = "s VERIFIED UNSAT"; fails = []
def chk(name, ok, info=""):
    print("%-4s %s %s" % ("ok" if ok else "FAIL", name, info)); ok or fails.append(name)
# --- witness
fs = glob.glob(R10 + "/certs/b468_m%d_n%d_*" % (m, n)); assert len(fs) == 1; s = open(fs[0]).read().strip()
assert "\n" not in s and 63 <= ord(s[0]) < 126; N = ord(s[0]) - 63; bits = [(ord(c) - 63) >> i & 1 for c in s[1:] for i in range(5, -1, -1)]
assert all(63 <= ord(c) <= 126 for c in s) and len(s) == 1 + -(-N * (N - 1) // 2 // 6); assert not any(bits[N * (N - 1) // 2:])
ed = [(i, j) for (j, i), b in zip(((j, i) for j in range(N) for i in range(j)), bits) if b]; adj = [set() for _ in range(N)]
for a, b in ed: adj[a].add(b); adj[b].add(a)
col, comps = {}, []
for v in range(N):
    if v in col: continue
    col[v] = 0; q = [v]
    for u in q:
        for t in adj[u]:
            if t not in col: col[t] = 1 - col[u]; q.append(t)
    comps.append((sum(col[u] == 0 for u in q), sum(col[u] == 1 for u in q)))
bip = all(col[a] != col[b] for a, b in ed); sizes = {0}
for a, b in comps: sizes = {s + a for s in sizes} | {s + b for s in sizes}
girth = 10 ** 9
for v in range(N):
    d, par, q = {v: 0}, {v: -1}, [v]
    for u in q:
        for t in adj[u]:
            if t not in d: d[t] = d[u] + 1; par[t] = u; q.append(t)
            elif par[u] != t: girth = min(girth, d[u] + d[t] + 1)
chk("witness", N == m + n and bip and m in sizes and len(ed) == ex and girth >= 10, "%s N=%d edges=%d bipartite=%s sides (%d,%d) possible=%s components=%d girth=%d" % (os.path.basename(fs[0]), N, len(ed), bip, m, n, m in sizes, len(comps), girth))
# --- ledgers
rd = lambda p: list(csv.DictReader(open(p)))
val = lambda r: int(r.get("ub") or r["ex"])
old = {(f, int(r["m"]), int(r["n"])): int(r["ex"]) for f, p in (("certified_upper.csv", R10 + "/certified_upper.csv"), ("aux_certified.csv", R10 + "/certify/aux_certified.csv")) for r in rd(p) if r["cake_lpr_verdict"] == OK}
mine = {}
for f in ("bounds.csv", "certified.csv"):
    for r in rd(G + "/" + f):
        k = (f, int(r["m"]), int(r["n"]), val(r)); chk("dup " + str(k), False) if k in mine else None; mine[k] = r
dep = {}
for i, r in enumerate(rd(G + "/deps.csv")): dep.setdefault((int(r["m"]), int(r["n"]), int(r["ub"])), []).append((i, int(r["uses_m"]), int(r["uses_n"]), int(r["uses_ub"]), r["source"]))
state, leavesrc, nedge = {}, set(), [0]
def trace(k, depth=0):
    f, a0, b0, u0 = k
    if state.get(k) == "open": fails.append("CYCLE"); print("FAIL cycle", k); return
    if k in state: return
    state[k] = "open"
    if k not in mine or mine[k]["verdict"] != OK or int(mine[k]["proof_bytes"]) <= 0: fails.append("row %s" % (k,)); print("FAIL row", k)
    D = dep.get(k[1:], []); first = D[0][0] if D else -1
    if not D: fails.append("no deps %s" % (k,))
    for i, a, b, u, src in D:
        nedge[0] += 1; good = False
        if src.startswith("trivial"): good = 1 <= a <= b and u >= (b if a == 1 else b + 1 if a == 2 else a * b)
        else:
            t = re.fullmatch(r"(?:(mindeg-deletion|monotone):ex\((\d+);(\d+)\)<=(\d+)|verified):([\w.]+)", src)
            if t:
                c, d, v = (a, b, u) if not t[1] else tuple(map(int, t.group(2, 3, 4)))
                if t[1] is None: good = True
                elif t[1] == "monotone": good = u >= v and sorted((c, d)) in (sorted((a + 1, b)), sorted((a, b + 1)))
                else: good = any(sorted((c, d)) == nb and (u + 1) - (u + 1) // sd > v for sd, nb in ((a, sorted((a - 1, b))), (b, sorted((a, b - 1)))))
                if t[5] in ("bounds.csv", "certified.csv"):
                    kk = (t[5], c, d, v); good &= kk in mine and dep.get(kk[1:], [(1 << 60,)])[-1][0] < first; good and trace(kk)
                else: good &= old.get((t[5], c, d)) == v; leavesrc.add((t[5], c, d, v))
        if not good: fails.append("dep"); print("FAIL dep", k, (a, b, u, src))
    state[k] = "done"
trace(("certified.csv", m, n, ex)); own = sorted(k[1:] for k in state)
chk("citations", not fails, "own rows reached %s; %d citations; %d rows of older ledgers" % (own, nedge[0], len(leavesrc)))
# --- profiles
U = {(a, b): u for _, a, b, u, _ in dep[m, n, ex]}; u = lambda a, b: U[min(a, b), max(a, b)]
clo = max(0, E - u(m, n - 1)); rlo = max(0, E - u(m - 1, n)); rhi = min(n, E - rlo * (m - 1)); chi = min(m, E - clo * (n - 1))
whi = max(w for w in range(m) if rlo + w * max(0, rlo - 1) <= n and 1 + w + w * max(0, rlo - 1) * max(0, clo - 1) <= m)
def parts(k, tot, lo):
    if k == 0:
        if tot == 0: yield ()
        return
    for a in range(lo, min(m, tot // k) + 1):
        for r in parts(k - 1, tot - a, a): yield (a,) + r
def minsq(W, big):      # least sum of squares of m integers in [0,m-1], sum W, first `big` >= big-1
    best = {0: 0}
    for i in range(m):
        nb = {}
        for s, v in best.items():
            for w in range(big - 1 if i < big else 0, min(m - 1, W - s) + 1):
                if nb.get(s + w, 1 << 30) > v + w * w: nb[s + w] = v + w * w
        best = nb
    return best.get(W, 1 << 30)
P, tot = [], 0
for p in parts(n, E, clo):
    tot += 1; W = sum(k * (k - 1) for k in p); Q = sum(k * (k - 1) ** 2 for k in p)
    if W * W <= m * (m * m - m - W + Q) and minsq(W, p[-1]) <= m * m - m - W + Q: P.append(" ".join("%d^%d" % (k, p.count(k)) for k in sorted(set(p))))   # first test: Cauchy
cu = [r for r in rd(G + "/cubes.csv") if (int(r["m"]), int(r["n"]), int(r["ub"])) == (m, n, ex)]
chk("profile list", sorted(P) == sorted({r["profile"] for r in cu}), "column min %d, row min %d; %d of %d multisets survive: %s" % (clo, rlo, len(P), tot, sorted(P)))
# --- trees
def kind(nd):
    if len(nd) == 0: return 0, whi
    if len(nd) == 1: return rlo, rhi
    k = len(nd) - 2; D = nd[1]
    if k < D: return clo, chi
    return (rlo, rhi) if k < D + sum(c - 1 for c in nd[2:2 + D]) else (clo, chi)
for p in sorted(P):
    L = [r["cube"] for r in cu if r["profile"] == p]
    if L == ["whole"]: print("     ", p, "whole"); continue
    lv = [tuple(map(int, c.split())) for c in L if c not in ("cover", "whole")]; S = set(lv); inn = {x[:i] for x in lv for i in range(len(x))}
    miss = [x + (d,) for x in inn for d in range(kind(x)[0], kind(x)[1] + 1) if x + (d,) not in S | inn]
    chk("tree " + p, len(S) == len(lv) and "whole" not in L and L.count("cover") == 1 and not miss and not S & inn, "leaves %d inner %d covers %d depth %d missing %d" % (len(lv), len(inn), L.count("cover"), max(map(len, lv)), len(miss)))
row = mine["certified.csv", m, n, ex]; txt = "".join(",".join(r.values()) + "\n" for r in cu); ar = dict(t.split("=") for t in row["encode_args"].split()[1:])
chk("totals", int(row["proof_bytes"]) == sum(int(r["proof_bytes"]) for r in cu) and row["proof_sha"] == hashlib.sha256(txt.encode()).hexdigest() and int(ar["runs"]) == len(cu) and int(ar["bases"]) == len(P) and int(ar["E"]) == E,
    "runs %d, bytes %s, seconds %.1f vs %s, distinct cnf %d" % (len(cu), row["proof_bytes"], sum(float(r["seconds"]) for r in cu), row["seconds"], len({r["cnf_sha"] for r in cu})))
chk("all runs verified", all(r["verdict"] == OK and int(r["proof_bytes"]) > 0 for r in cu)); print("RESULT", m, n, ex, "PASS" if not fails else "FAIL %s" % fails[:3]); sys.exit(bool(fails))
