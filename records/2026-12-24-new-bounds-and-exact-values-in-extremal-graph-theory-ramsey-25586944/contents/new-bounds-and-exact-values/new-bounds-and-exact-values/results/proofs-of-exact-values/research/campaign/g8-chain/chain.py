#!/usr/bin/env python3
"""Master check of the girth-8 table ex(m,n;{C4,C6}).   chain.py [--work DIR] [--no-fetch] [--hashes N|all] [--out DIR]
Reads every certified ledger from the thread branches (pinned commits are printed), turns each into implications
"inputs => ex(m,n) <= g" (adapters.py), and works out by one pass in order of m+n what is proved with no assumption left.
Own rules, re-derived here and never read from a ledger:
  T  ex(1,n) = n, ex(2,n) <= n+1                                    (two rows share at most one column)
  S  star bound ex(m,n) <= n + floor(m^2/4), either side             (Neuwirth 2001; proof in g8-c/README.md)
  D  deletion of a minimum-degree vertex                             (g8-d/README.md, Lemma D)
  M  degrees >= 3 and a vertex of degree D force 5D on its side      (g8-d/README.md, Lemma M)
  C  no pair of degree sequences survives F1, F2, F3 (multi-deletion, up to 4+4 vertices)   (g8-d/pair-referee/REPORT.md)
Every use is recorded as a number that was already proved for a cell with smaller m+n; a violation aborts (circular use).
'strict' uses only implications whose files are pinned by sha256 in refereed.csv; 'all' adds the others that their thread claims.  Exit code 1 if any defect is found."""
import gzip, argparse, csv, glob, hashlib, itertools, json, os, random, re, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import adapters as A, outside
from adapters import key, multisets
H = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.abspath(H + "/../../.."); C_ = "research/campaign/"
RES = ["research/results/bipartite-girth8-rect", "research/results/sat-certification"]
SRC = [("claude/exact-g8-a", ["g8-a"]), ("claude/exact-g8-b", ["g8-b"]), ("claude/exact-g8-c", ["g8-c"]), ("claude/exact-g8-d", ["g8-d"]), ("claude/exact-g8-e", ["g8-e"]),
       ("claude/exact-g8-theory", ["g8-theory"]), ("claude/exact-g10-c", ["g8-m26-29", "g8-row24", "g8-m26-29-lp"]), ("claude/stoic-pasteur-l7fg7w", ["g8-m14"]), ("claude/exact-zar", ["g8-hard"])]
PM = 29; PN = 36; PATCHED = ("26_32_101",)
def git(*a, **k): return subprocess.run(["git", "-C", REPO, *a], check=True, capture_output=True, **k).stdout
def checkout(work, fetch):
    if fetch: git("fetch", "-q", "origin")
    br = [b.strip()[7:] for b in git("branch", "-r", text=True).splitlines() if "->" not in b]; src = [(b, list(l)) for b, l in SRC]; where = {}
    owned = {x for _, l in SRC for x in l}                              # a copy of a listed folder on another branch is ignored
    for b in br:                                                        # g8-hard* and conditional ledgers may live on any branch
        for d in {p.split("/")[2] for p in git("ls-tree", "-r", "--name-only", "origin/" + b, C_, text=True).splitlines() if re.match(C_ + r"g8-hard[^/]*/", p)} - owned: src.append((b, [d]))
    for b, ds in src:
        if b not in br: print("branch missing:", b); continue
        h = git("rev-parse", "origin/" + b, text=True).strip(); d = "%s/%s" % (work, b.replace("/", "_")); os.makedirs(d, exist_ok=True)
        have = set(git("ls-tree", "-d", "-r", "--name-only", h, "research", text=True).splitlines())
        want = [C_ + x for x in ds if C_ + x in have]
        subprocess.run(["tar", "x", "-C", d], input=git("archive", h, *RES, *want), check=True)
        print("  %-34s %s  %s%s" % (b, h[:10], " ".join(ds), "" if len(want) == len(ds) else "   (ledger absent)")); [where.__setitem__(x, d) for x in ds if C_ + x in have]
    return where
# ---------------------------------------------------------------- counting filters (own code, same as g8-d/pair-referee/ref_pairs.py)
def lowdeg(M, r):
    s = 0
    for d, k in M:
        k = min(r, k); s += k * d; r -= k
        if not r: break
    return s
def F1(X, B, nb): return all((lowdeg(B, r) - min(r, sum(k for _, k in B))) * (X[0][0] - 1) <= nb - r for r, _ in X)
def F2(R, D, m, n, e):
    a = [[r, r * k] for r, k in R]; b = [[d, d * k] for d, k in reversed(D)]; i = j = t = 0
    while i < len(a) and j < len(b):
        k = min(a[i][1], b[j][1]); t += k * (a[i][0] - 1) * (b[j][0] - 1); a[i][1] -= k; b[j][1] -= k
        i += not a[i][1]; j += not b[j][1]
    return t <= m * n - e
@lru_cache(None)
def nparts(t, k, mx): return 1 if t == 0 else 0 if k == 0 or mx == 0 else nparts(t, k, mx - 1) + (nparts(t - mx, k - 1, mx) if t >= mx else 0)
def survivors(m, n, e, U, cap, first=False):
    """list of surviving (D,R), or None if there are more than cap pairs to try"""
    cm, rm = e - U(m, n - 1), e - U(m - 1, n)
    if cm < 1 or rm < 1: return None
    if cm * n > e or rm * m > e: return []
    if nparts(e - cm * n, n, m - cm) * nparts(e - rm * m, m, n - rm) > cap: return None
    S = 4; Rs = []
    for R in multisets(m, e, rm, n): Rs.append((R, [lowdeg(R, q) for q in range(S + 1)]))
    lim = [[U(m - s, n - t) if s + t else 0 for t in range(S + 1)] for s in range(S + 1)]; out = []
    for D in multisets(n, e, cm, m):
        ld = [lowdeg(D, q) for q in range(S + 1)]
        for R, lr in Rs:
            if any(e - lr[s] - ld[t] > lim[s][t] for s in range(S + 1) for t in range(S + 1) if s + t): continue
            if F1(R, D, n) and F1(D, R, m) and F2(R, D, m, n, e):
                out.append((D, R))
                if first: return out
    return out
# ---------------------------------------------------------------- the pass
class Circular(Exception): pass
def solve(imps, table, cap=20000):
    V = {}; why = {}; cur = None; by = {}
    for I in imps: by.setdefault((I["m"], I["n"]), []).append(I)
    def U(a, b):
        if min(a, b) <= 0: return 0
        a, b = key(a, b)
        if cur and a + b >= sum(cur): raise Circular("(%d,%d) used for (%d,%d)" % (a, b, *cur))
        return V[a, b]
    for N in range(2, PM + PN + 5):
        for m in range(max(1, N - PN - 2), N // 2 + 1):
            n = N - m; cur = (m, n)
            for a, b in [k for I in by.get(cur, []) for k in I["inputs"]]:
                if a + b >= N: raise Circular("(%d,%d) is an input of (%d,%d)" % (a, b, m, n))
            if m == 1: V[cur] = n; why[cur] = ("T", {}); continue
            if m == 2: V[cur] = n + 1; why[cur] = ("T", {}); continue
            v, w = min((n + m * m // 4, ("S", {})), (m + n * n // 4, ("S", {})), key=lambda x: x[0])
            def low(x, r):
                nonlocal v, w
                if x < v: v, w = x, r
            for a, b, s in ((m, n - 1, n), (m - 1, n, m)):
                if key(a, b) not in V: continue
                u = U(a, b); e = u
                while e + 1 - (e + 1) // s <= u: e += 1
                low(e, ("D", {key(a, b): u}))
            for I in by.get(cur, []):
                if I["ub"] >= v: continue
                if "pairs" in I:
                    s = survivors(*I["shape"], U, 10 ** 7)
                    if s is None or not all(p in I["pairs"] for p in s): I["blocked"] = "pair list not covered (%s surviving pairs)" % (None if s is None else len(s)); continue
                    low(I["ub"], (I["src"], {key(m - s, n - t): U(m - s, n - t) for s in range(5) for t in range(5) if s + t and m - s > 0 and n - t > 0}))
                elif all(U(*k) <= x for k, x in I["inputs"].items()): low(I["ub"], (I["src"], {k: V[k] for k in I["inputs"]}))
            while m >= 3 and n > 3 and (m - 1, n) in V:
                e = v; uc, ur = U(m, n - 1), U(m - 1, n)
                if e - uc >= 3 and e - ur >= 3 and ((e > 3 * m and n < 20) or (e > 3 * n and m < 20)): v, w = e - 1, ("M", {key(m, n - 1): uc, (m - 1, n): ur}); continue
                s = survivors(m, n, e, U, cap if cur not in table else 10 * cap, True)
                if s != []: break
                v, w = e - 1, ("C", {key(m - s, n - t): U(m - s, n - t) for s in range(5) for t in range(5) if s + t and m - s > 0 and n - t > 0})
            V[cur] = v; why[cur] = w
    return V, why
def lower(table):
    L = dict(table); g = lambda a, b: L.get(key(a, b), 0) if min(a, b) else 0
    for N in range(2, 70):
        for m in range(1, N // 2 + 1): n = N - m; L[m, n] = max(g(m, n), n if m == 1 else 0, g(m - 1, n) + 1 if m > 1 else 0, g(m, n - 1) + 1)
    for N in range(69, 3, -1):
        for m in range(1, N // 2 + 1):
            n = N - m; e = L[m, n]
            for a, b, d in ((m - 1, n, e // m), (m, n - 1, e // n)):
                if min(a, b) > 0: L[key(a, b)] = max(g(a, b), e - d)
    return L
def blockers(V, L, table):
    """remaining SAT jobs for each open cell: follow deletion whenever the value it needs is not below the known lower bound"""
    @lru_cache(None)
    def need(m, n, v):
        if V[m, n] <= v: return frozenset()
        e = v + 1; opt = []
        for a, b, s in ((m, n - 1, n), (m - 1, n, m)):
            k = key(a, b); w = e - e // s - 1
            if k in V and w >= L[k]: opt.append(need(*k, w))
        if opt: return min(opt, key=lambda q: (len(q), sorted(q)))
        return frozenset({(m, n, e)}).union(*[need(*k, L[k]) for k in (key(m, n - 1), key(m - 1, n)) if k in V])
    return {c: need(*c, table[c]) for c in table if V[c] > table[c]}
def witness(f, m, n, e):
    b = [ord(c) - 63 for c in open(f).read().split()[0]]; N = b[0]; bits = [x >> (5 - k) & 1 for x in b[1:] for k in range(6)]; adj = [set() for _ in range(N)]; t = 0
    for j in range(N):
        for i in range(j):
            if bits[t]: adj[i].add(j); adj[j].add(i)
            t += 1
    for s in range(N):                                                   # no cycle of length <= 7
        d = {s: 0}; p = {s: -1}; q = [s]
        for u in q:
            for v in adj[u]:
                if v == p[u]: continue
                if v in d:
                    if d[u] + d[v] + 1 < 8: return False
                else: d[v] = d[u] + 1; p[v] = u; q.append(v)
    col = {}; sizes = {0}
    for s in range(N):
        if s in col: continue
        col[s] = 0; q = [s]
        for u in q:
            for v in adj[u]:
                if v not in col: col[v] = 1 - col[u]; q.append(v)
                elif col[v] == col[u]: return False
        k = sum(col[u] == 0 for u in q); sizes = {x + y for x in sizes for y in (k, len(q) - k)}
    return N == m + n and m in sizes and sum(map(len, adj)) == 2 * e
def regen(job):
    sha, argv, cwd = job; f = tempfile.mktemp(".cnf")
    try:
        if argv is None and cwd[0] == "g8c":
            t = subprocess.run([sys.executable, "-c", "import sys;from encode_root import cnf_text;p=lambda s:tuple(map(int,s.split(','))) if s!='-' else ();a=sys.argv;sys.stdout.write(cnf_text(*map(int,a[1:6]),p(a[6]),p(a[7])))", *map(str, cwd[2]), *cwd[3]], cwd=cwd[1], capture_output=True, check=True).stdout
        elif argv is None and cwd[0] == "th":
            subprocess.run([sys.executable, "-c", A.RECB + "i,k=int(sys.argv[1]),int(sys.argv[2]); r,z,U=setup(i); q=r['profiles'][k]; tenc.write(sys.argv[3],*penc.build(*z,T(q['profile']),U,r['mode'],tuple(q['rows']) if 'rows' in q else None))", str(cwd[2]), str(cwd[3]), f], cwd=cwd[1], capture_output=True, check=True); t = open(f, "rb").read()
        elif argv is None:
            m, n, E, a, b, d = cwd; argv = [sys.executable, d + "encode.py", m, n, E, "46", f, a, b]; subprocess.run(list(map(str, argv)), capture_output=True, check=True); t = open(f, "rb").read()
        elif argv[-1] == ">": t = subprocess.run(list(map(str, argv[:-1])), capture_output=True, check=True).stdout
        else: subprocess.run([f if x == "@" else str(x) for x in argv], check=True, capture_output=True); t = open(f, "rb").read()
        return hashlib.sha256(t).hexdigest() == sha
    except subprocess.CalledProcessError as x: return "error: " + x.stderr.decode()[-200:]
    finally:
        if os.path.exists(f): os.remove(f)
def load(where):
    any_ = next(iter(where.values())); imps = A.satcert(any_) + A.certify(any_)
    for nm, f in (("g8-a", A.g8a), ("g8-b", A.g8b), ("g8-c", A.g8c), ("g8-d", A.g8d), ("g8-e", A.g8e), ("g8-theory", A.g8theory), ("g8-m26-29", A.m26), ("g8-hard", lambda w: A.g8hard(w, use=lambda d, t: not A.plain_opts(d, t)))):
        if nm not in where: continue
        try: imps += f(where[nm])
        except Exception as x: A.defects.append(("adapter", nm, type(x).__name__, str(x).strip().splitlines()[-1][:200] if str(x).strip() else ""))
    # data only; the checker is the reviewed code (zar's at 88d2be5, copied from ../g8-d-hard).  Both are put together in this private checkout, at the folder depth the code expects.
    for nm, sub, src, name in (("g8-b", "g8-b/lp", "g8-b lp", "g8-b-lp"), ("g8-hard", "g8-hard", "g8-hard data", "g8-hard-data"), ("g8-hard", "g8-hard", "g8-hard data", "g8-hard-data-patched"), ("g8-row24", "g8-row24", "g8-row24 data", "g8-row24-data"), ("g8-m26-29-lp", "g8-m26-29-lp", "g8-m26-29-lp data", "g8-m26-29-lp-data"), ("g8-theory", "g8-theory/lp", "g8-theory lp", "g8-theory-lp-data")):
        if nm not in where: continue
        try:
            lp, d = where[nm] + "/research/campaign/" + sub, where[nm] + "/research/campaign/" + name
            if not os.path.exists(lp): continue
            shutil.rmtree(d, ignore_errors=True); shutil.copytree(lp, d)
            own = ("star_lp", "nbhd_lp") if nm in ("g8-row24", "g8-m26-29-lp") else ()       # g10-c's patch: the size row of a degree class without a possible type is kept (0 = size, a contradiction).  Its certificates need it; the
            for f in glob.glob(d + "/*.py"):                            # audit thread read it line by line (audit/lp-referee/REPORT.md).  Like all files it counts only at the pinned content.  Otherwise none of the thread's own code
                if os.path.basename(f)[:-3] not in own: os.remove(f)
            for f in {"audit", "bounds", "nbhd_lp", "star_lp", "rooted", "run_rooted", "referee_check"} - set(own): shutil.copy(os.path.dirname(H) + "/g8-d-hard/%s.py" % f, d)
            if name == "g8-hard-data-patched":                          # certificates that need the size row: g10-c's reviewed model files, for these cells only
                for f in ("star_lp", "nbhd_lp"): shutil.copy(where["g8-row24"] + "/research/campaign/g8-row24/%s.py" % f, d)
            for p in glob.glob(d + "/*.jsonl.gz"):                      # g10-c stores certificates gzipped
                assert not os.path.exists(p[:-3]), "both %s and its .gz exist" % p[:-3]
                with gzip.open(p, "rb") as x, open(p[:-3], "wb") as y: shutil.copyfileobj(x, y)
                os.remove(p)
            for p in glob.glob(d + "/minimal_*.csv"):                    # audit.py opens assumes_m_n.csv but, with G8BOUNDS set, does not use it
                if not os.path.exists(p.replace("minimal_", "assumes_")): shutil.copy(p, p.replace("minimal_", "assumes_"))
            if nm == "g8-theory":                                        # the cells its lp/README.md claims; it has no certified.csv there.  The list only says what to try
                open(d + "/certified.csv", "w").write("family,m,n,ex_at_most,assumes\n" + "".join("g8,%d,%d,%d,minimal_%d_%d.csv\n" % (m, n, g, m, n) for m, n, g in ((25, 28, 89), (25, 29, 91), (25, 30, 93), (25, 32, 98), (25, 33, 100))))
            if nm in ("g8-row24", "g8-m26-29-lp", "g8-theory"): imps += A.mixed(where[nm], d + "/", None, src, "certified.csv"); continue      # g10-c
            imps += A.g8hard(None, d + "/", src, A.plain_opts if nm != "g8-hard" else lambda d_, t_: A.plain_opts(d_, t_) and (t_ in PATCHED) == name.endswith("-patched"))
            if nm == "g8-b": M = A.mixed(where[nm], d + "/", H + "/lemmas"); imps += M; [print("g8-b mixed (%d,%d)<=%d:" % (i["m"], i["n"], i["ub"]), i["routes"]) for i in M]
        except Exception as x: A.defects.append(("adapter", src, type(x).__name__, str(x)[-200:]))
    enc = where["g8-b"] + "/research/campaign/g8-b/"
    for d in {w for k, w in where.items() if k == "g8-m14" or k.startswith("g8-hard")}: imps += A.coord(d, enc)
    return imps
def graph_ok(m, n, M, e):
    """M: rows as bitmasks.  Sides m, n, e edges, no C4, no C6"""
    if len(M) != m or any(x >> n for x in M) or sum(bin(x).count("1") for x in M) != e: return False
    if any(bin(x & y).count("1") > 1 for x, y in itertools.combinations(M, 2)): return False
    return not any(x & y and y & z and x & z and not x & y & z for x, y, z in itertools.combinations(M, 3))
def known(lb=None):
    """graphs found on the way (SAT answers) and g8-a's lb.json, all re-checked: lower bounds, used only to plan and to catch false bounds"""
    K = {}
    if lb and os.path.exists(lb):
        for c, g in json.load(open(lb)).items():
            m, n = map(int, c.split(",")); M = [sum(1 << j for j in r) for r in g]; e = sum(map(len, g))
            if graph_ok(m, n, M, e): K[key(m, n)] = max(e, K.get(key(m, n), 0))
            else: A.defects.append(("lb.json", m, n, e))
    p = H + "/pairs/lower.csv"
    for l in open(p) if os.path.exists(p) else []:
        m, n, e, g = l.strip().split(","); m, n, e = int(m), int(n), int(e)
        if graph_ok(m, n, [int(x, 16) for x in g.split()], e): K[key(m, n)] = max(e, K.get(key(m, n), 0))
        else: A.defects.append(("lower.csv", m, n, e))
    return K
def local():
    """pairs/*.csv of this folder (pair_run.py): the refereed pair method run by g8-d"""
    return [i for p in sorted(glob.glob(H + "/pairs/pairs_*.csv")) for i in A.pairs(p, "g8-chain", True, A.LOC)] + A.g8theory(None, H + "/theory", "g8-chain profiles") + A.g8hard(None, os.path.dirname(H) + "/g8-d-hard/", "g8-d-hard")
def cache_key(j, enc):
    """CNF hash, command, content of every encoder file (import closure), of the ledger row that defines the case, and the library versions"""
    sh = lambda x: short(x) if isinstance(x, str) and os.path.isabs(x) else x; row = fsha("%s/implications.jsonl#%d" % (j[2][1], j[2][2] + 1)) if j[1] is None and j[2][0] == "th" else ""
    return hashlib.sha256(repr([j[0], [sh(str(x)) for x in (j[1] or [])], [sh(x) for x in (j[2] or [])], row, sorted((short(f), fsha(f)) for f in enc), A.VERSIONS]).encode()).hexdigest()
PINS = H + "/refereed.csv"; COUNTS = H + "/refereed_counts.csv"     # number of CNF records per cell as stated in, or counted for, the referee report
@lru_cache(None)
def fsha(f):                               # "file#k": line k only, so that lines added later do not inherit a status
    if f.startswith(("LINK ", "PROGRAM ")): return "never accepted"
    p, _, k = f.partition("#"); b = open(p, "rb").read(); return hashlib.sha256(b.splitlines()[int(k) - 1] if k else b).hexdigest()
short = lambda f: f if f.startswith(("LINK ", "PROGRAM ")) else re.sub(r"^.*/research/", "research/", os.path.abspath(f))
def set_ref(imps):
    """refereed = every file the implication rests on has a pinned (path, sha256).  A moving branch head cannot change what counts."""
    P = {(r["file"], r["sha256"]) for r in A.rows(PINS) if (r["referee"] or "").strip()}
    N = {(r["ledger"], int(r["m"]), int(r["n"]), int(r["bound"])): r for r in A.rows(COUNTS)}
    for i in imps:
        c = i["counts"] = N.get((i["src"], i["m"], i["n"], i["ub"])); i["unpinned"] = [short(f) for f in i["files"] if (short(f), fsha(f)) not in P]
        if c and int(c["cases"]) != i["n_cnf"]: i["unpinned"].append("CASE COUNT %d, the referee saw %s" % (i["n_cnf"], c["cases"]))
        i["ref"] = not i["unpinned"]
    return imps
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--work"); ap.add_argument("--no-fetch", action="store_true"); ap.add_argument("--hashes", default="0"); ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--out", default=H); ap.add_argument("--cache", help="file of CNF hashes already regenerated, for resuming; a total from such a run is PROVISIONAL"); ap.add_argument("--pin", help="regex on the ledger name: record the current files as refereed"); ap.add_argument("--cell", nargs="*"); ap.add_argument("--lines", help="with --pin: only implications resting on file#k with k in A-B"); ap.add_argument("--by", default=""); a = ap.parse_args()
    if a.pin and not a.by.strip(): ap.error("--pin needs --by: name the referee report")
    if a.hashes == "all" and not a.cache: A.AUDITED = None
    work = a.work or tempfile.mkdtemp(); print("sources"); where = checkout(work, not a.no_fetch); imps = load(where) + local()
    if a.pin:
        old = A.rows(PINS); new = sorted({(short(f), fsha(f)) for i in imps if re.fullmatch(a.pin, i["src"]) and (not a.cell or "%d,%d" % (i["m"], i["n"]) in a.cell) and (not a.lines or any("#" in f and int(a.lines.split("-")[0]) <= int(f.split("#")[1]) <= int(a.lines.split("-")[1]) for f in i["files"])) for f in i["files"] if not f.startswith(("LINK ", "PROGRAM "))} - {(r["file"], r["sha256"]) for r in old})
        with open(PINS, "a", newline="") as f:
            w = csv.writer(f, lineterminator="\n"); old or w.writerow(["file", "sha256", "referee"]); w.writerows([*x, a.by] for x in new)
        print("pinned", len(new), "files"); return 0
    set_ref(imps)
    print("case counts (now / in the referee report):", "; ".join("%s (%d,%d)<=%d %d/%s" % (i["src"], i["m"], i["n"], i["ub"], i["n_cnf"], i["counts"]["cases"] if i["counts"] else "not stated") for i in imps if i["n_cnf"] != 1 or i["counts"]))
    for f, s in sorted({(f, i["src"]) for i in imps for f in i["unpinned"]}): print("  not refereed at this content: %-28s %s" % (s, f))
    T = {key(int(r["m"]), int(r["n"])): (int(r["ex"]), r["new"], r["cert"]) for r in csv.DictReader(open(REPO + "/" + RES[0] + "/exact_table.csv"))}; table = {k: v[0] for k, v in T.items()}
    for (m, n), (e, _, c) in T.items():
        if not witness(REPO + "/" + RES[0] + "/certs/" + os.path.basename(c), m, n, e): A.defects.append(("witness", m, n, c))
    print("implications: %d from %d CNF records; %d witness graphs checked" % (len(imps), sum(i["n_cnf"] for i in imps), len(T)))
    if a.hashes != "0":
        rnd = random.Random(int.from_bytes(os.urandom(4), "big")); by = {}
        for i in imps: by.setdefault(i["src"], []).extend(i["regen"])
        for s, J in by.items():
            J = list({(j[0], str(j[1:])): j for j in J}.values()); J = J if a.hashes == "all" else rnd.sample(J, min(len(J), int(a.hashes)))
            enc = {f for i in imps if i["src"] == s for f in i["files"] if f.endswith(".py")}
            keys = [cache_key(j, enc) for j in J]; have = set(open(a.cache).read().split()) if a.cache and os.path.exists(a.cache) else set(); r = [None] * len(J); fresh = 0; t0 = time.time()
            miss = [k for k in range(len(J)) if keys[k] not in have]
            for k in range(len(J)): r[k] = True
            with ThreadPoolExecutor(a.jobs) as ex:
                for k, x in zip(miss, ex.map(lambda k: regen(J[k]), miss)):
                    r[k] = x; fresh += 1
                    if x is True and a.cache: open(a.cache, "a").write(keys[k] + "\n")
            print("  CNF hashes %-42s %d of %d match (%d now, %d from the cache) %.0f s" % (s, r.count(True), len(r), fresh, len(J) - fresh, time.time() - t0), flush=True)
            for j, x in zip(J, r):
                if x is not True: A.defects.append(("hash", s, j[0][:12], str(x)[:150]))
    L = lower({**known(where.get("g8-a", "") + "/research/campaign/g8-a/lb.json"), **table}); res = {}
    for nm, S in (("strict", [i for i in imps if i["ref"]]), ("all", imps)):
        V, why = solve(S, table); B = blockers(V, L, table); res[nm] = V, why, B
        for c in V:
            if V[c] < L.get(c, 0): A.defects.append(("bound below a known graph", *c, V[c]))
        new = [c for c in table if T[c][1].lower().startswith("yes")]
        full = a.hashes == "all" and not a.cache and not A.defects
        print("\n%s: " % nm + ("NOT ALL REFEREED: " if nm == "all" else "") + ("" if full else "PROVISIONAL (only --hashes all without --cache gives a total to quote): ") + "%d of %d table cells proved (%d of %d marked new)" % (sum(V[c] == table[c] for c in table), len(table), sum(V[c] == table[c] for c in new), len(new)))
        pn = [c for c in new if V[c] == table[c]]; ol = [c for c in pn if outside.one_line(c, table)]; print("  of the %d new cells proved, %d are one-line consequences (min-degree deletion) of a neighbouring table cell; %d are not" % (len(pn), len(ol), len(pn) - len(ol)))
        for c in sorted(B, key=lambda c: (sum(c), c)): print("  open (%d,%d)=%d proved <=%d  remaining refutations: %s" % (*c, table[c], V[c], " ".join("(%d,%d)@%d" % j for j in sorted(B[c], key=lambda j: (j[0] + j[1], j)))))
        G = {**L, **{c: min(V[c], L.get(c, V[c])) for c in V}}; U = lambda a, b: G[key(a, b)] if min(a, b) > 0 else 0      # goals, NOT proved: only for sizing jobs
        jobs = sorted(set().union(*B.values()), key=lambda j: (j[0] + j[1], j)); print("  distinct remaining refutations: %d.  Surviving degree pairs of each IF all its inputs hold (0 = counting alone finishes it, ? = too many to list):" % len(jobs))
        sz = [(j, survivors(*j, U, 300000)) for j in jobs]; print("   ", "  ".join("(%d,%d)@%d:%s" % (*j, "?" if q is None else len(q)) for j, q in sz))
    print("\n(one-line consequences are listed in status.csv, last column)"); B = outside.graphs(); u = outside.published()
    with open(a.out + "/outside.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow("mode,m,n,ex,bound_from_published_facts,follows_from_published_facts,rule,graph_from_witness,rows_hex".split(","))
        for k in ("strict", "all"): outside.report(res[k][0], res[k][1], table, k + ("" if k == "strict" else " (NOT ALL REFEREED)"), w, B, u)
    with open(a.out + "/status.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow("m,n,ex,new,strict_bound,strict_rule,all_bound,all_rule,remaining_strict,remaining_all,one_line_consequence_of".split(","))
        for c in sorted(T, key=lambda c: (sum(c), c)): w.writerow([*c, table[c], T[c][1], res["strict"][0][c], res["strict"][1][c][0], res["all"][0][c], res["all"][1][c][0]] + [" ".join("(%d;%d)@%d" % j for j in sorted(res[k][2].get(c, ()))) for k in ("strict", "all")] + ["(%d;%d)" % o if (o := outside.one_line(c, table)) else ""])
    with open(a.out + "/derivation.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow(["mode", "m", "n", "bound", "rule", "uses"])
        for k in res:
            for c, x in res[k][1].items():
                if c[0] >= 3: w.writerow([k, *c, res[k][0][c], x[0], " ".join("(%d;%d)<=%d" % (*q, v) for q, v in sorted(x[1].items()))])
    print("\nin progress (no claim made):", *("\n  %s (%s,%s): %s" % p for p in A.progress)); print("DEFECTS: %d" % len(A.defects), *("\n  " + str(d) for d in A.defects)); return bool(A.defects)
if __name__ == "__main__": sys.exit(main())
