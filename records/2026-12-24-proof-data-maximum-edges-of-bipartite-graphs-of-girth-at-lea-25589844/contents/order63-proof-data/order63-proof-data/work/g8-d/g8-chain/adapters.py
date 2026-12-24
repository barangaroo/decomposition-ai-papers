"""Ledger adapters for chain.py.  Each returns a list of implications (dicts):
  m,n,ub      conclusion ex(m,n) <= ub                 inputs  {(a,b): v}: needs ex(a,b) <= v (a<=b), all with a+b < m+n
  src         ledger                                    files   what it rests on; ref (set by chain.py) = every file has a pinned sha256 in refereed.csv
  n_cnf       number of CNF records, each with a 64-hex CNF hash, a 64-hex proof hash and the verdict `s VERIFIED UNSAT`
  regen       list of (cnf_sha, argv, cwd): argv writes the CNF to the path that replaces '@'
An incomplete case list in a ledger that CLAIMS the cell is a DEFECT; in a file no certified.csv claims, it is only 'in progress'.
Case lists are recomputed here.  Types and pairs: own enumeration (this file, ../g8-d/pair-referee/ref_pairs.py).  g8-a, g8-c, g8-e, g8-theory, m26:
the thread's own generator is run, because the list is defined by its written proof."""
import collections, ast, csv, glob, gzip, hashlib, json, os, re, subprocess, sys, tempfile
HEX = re.compile(r"[0-9a-f]{64}$"); OK = "s VERIFIED UNSAT"; LOC = os.path.dirname(os.path.abspath(__file__)) + "/encode_loc.py"      # refereed copy, g8-b bfa9970
key = lambda a, b: (min(a, b), max(a, b)); PY = sys.executable
defects, progress = [], []
def closure(files):
    """files plus every local .py they import, directly or not (module looked up next to the importing file), found by parsing, not by a list"""
    todo = list(files); seen = []
    while todo:
        f = todo.pop()
        if f in seen: continue
        seen.append(f)
        if f.startswith(("LINK ", "PROGRAM ")): continue
        if not f.endswith(".py"): continue
        for x in ast.walk(ast.parse(open(f).read())):
            mods = [y.name for y in x.names] if isinstance(x, ast.Import) else [x.module] + [y.name for y in x.names] if isinstance(x, ast.ImportFrom) and x.module else [y.name for y in x.names] if isinstance(x, ast.ImportFrom) else []
            todo += [p for p in (os.path.join(os.path.dirname(f), q.replace(".", "/") + ".py") for q in mods) if os.path.exists(p)]
    return seen
_open = []                                 # stack of sets being recorded in this process
def _hook(ev, x):
    if ev == "open" and _open and isinstance(x[0], (str, bytes)) and not (isinstance(x[1], str) and x[1][:1] in "wax"):
        q = os.path.abspath(os.fsdecode(x[0])); p = os.path.realpath(q)
        if "/research/" in q or "/research/" in p:
            for s in _open: s.add("LINK " + q if p != os.path.realpath(os.path.dirname(q)) + "/" + os.path.basename(q) else p)
sys.addaudithook(_hook)
class traced:
    """with traced() as F: ...   F = every file below research/ that this process, or any Python process started by child(), opens for reading"""
    def __enter__(s): s.f = set(); _open.append(s.f); return s.f
    def __exit__(s, *e): _open[:] = [x for x in _open if x is not s.f]
def child(argv, cwd, timeout=3000, **env):
    t = tempfile.mktemp(); pc = tempfile.mkdtemp()
    r = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=dict(os.environ, PYTHONPATH=os.path.dirname(os.path.abspath(__file__)) + "/trace" + os.pathsep + cwd, PYTHONDONTWRITEBYTECODE="1", PYTHONPYCACHEPREFIX=pc, CHAIN_TRACE=t, **env))
    got = set(open(t).read().split("\n")) - {""} if os.path.exists(t) else set()
    if not got: raise RuntimeError("no file trace from " + " ".join(argv[:2]))
    for s in _open: s |= {CHILD + f if os.path.basename(f) in CLAIMS and not f.startswith(("LINK ", "PROGRAM ")) else f for f in got}      # a claim file read by a child process is data, not a claim: no exemption
    os.path.exists(t) and os.remove(t); return r
def recorded(f):
    """adapter whose implications all rest on everything it opened"""
    def g(*x, **k):
        with traced() as F: out = f(*x, **k)
        for i in out: i["files"] = needed(i["files"], F)
        return out
    return g
CHILD = "child:"
CLAIMS = ("certified.csv", "conditional.csv")            # a thread's list of claimed cells: read, but it can only restrict what is used, so it needs no pin
def rows(p, **k): return list(csv.DictReader(open(p, newline=""), **k)) if os.path.exists(p) else []
import importlib.metadata as _im
VERSIONS = [sys.version.split()[0]] + [_im.version("python-sat")]
EMPTY = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"      # sha256 of the empty file: never a CNF or a proof
def good(c, p, v): return bool(HEX.match(c or "") and HEX.match(p or "") and v == OK and EMPTY not in (c, p))
def needed(listed, read):
    """listed files with their import closure, plus everything that was actually opened.  A file pinned line by line (file#k) is not needed as a whole."""
    L = [f if f.startswith(("LINK ", "PROGRAM ")) else os.path.realpath(f.split("#")[0]) + ("#" + f.split("#")[1] if "#" in f else "") for f in closure(listed)]; bylines = {f.split("#")[0] for f in L if "#" in f}
    read = [f[len(CHILD):] for f in read if f.startswith(CHILD)] + [f for f in read if not f.startswith(CHILD) and os.path.basename(f) not in CLAIMS]
    return sorted(set(L) | {f for f in read if f not in bylines and not f.endswith("/trace/sitecustomize.py")})
def imp(m, n, ub, inputs, src, files, n_cnf, regen=(), **kw):
    """files: every file the implication rests on (records, and the generator or encoder that defines its cases).  Refereed = all of them are pinned."""
    I = {}
    for (a, b), v in inputs:
        if min(a, b) >= 1: I[key(a, b)] = min(v, I.get(key(a, b), 10 ** 9))
    a, b = key(m, n); kw.setdefault("read", ()); return dict(m=a, n=b, ub=ub, inputs=I, src=src, files=needed(files, kw.pop("read", ())), ref=False, n_cnf=n_cnf, regen=list(regen), **kw)
def sub(code, cwd, *args, timeout=900):
    r = child([PY, "-c", code, *args], cwd, timeout)
    if r.returncode: raise RuntimeError(r.stderr[-1500:])
    return json.loads(r.stdout.splitlines()[-1])

# ---- old ledgers ------------------------------------------------------------------------------------------------------------------
@recorded
def satcert(root):
    d = root + "/research/results/sat-certification/"; out = []
    for r in rows(d + "certified_cells.csv"):
        if r["fam"] != "46": continue
        m, n, E, rd, cd = (int(r[k]) for k in ("m", "n", "unsat_at", "rowdeg", "coldeg"))
        if not good(r["cnf_sha"], r["proof_sha"], r["check"]) or E != int(r["value"]) + 1: defects.append(("sat-certification", m, n, "bad row")); continue
        I = ([((m - 1, n), E - rd)] if rd else []) + ([((m, n - 1), E - cd)] if cd else [])
        out.append(imp(m, n, E - 1, I, "sat-certification", [d + "certified_cells.csv", d + "encode.py"], 1, [(r["cnf_sha"], None, (m, n, E, rd, cd, d))]))
    return out
@recorded
def certify(root):
    d = root + "/research/results/bipartite-girth8-rect/"; out = []
    for f in ("certified_upper.csv", "certified_upper_readoff.csv"):
        for r in rows(d + f):
            m, n, E = int(r["m"]), int(r["n"]), int(r["ex"]) + 1; a, b = int(r.get("rowmin") or 0), int(r.get("colmin") or 0)
            if not good(r["cnf_sha"], r["proof_sha"], r["cake_lpr_verdict"]): defects.append((f, m, n, "bad row")); continue
            I = ([((m - 1, n), E - a)] if a else []) + ([((m, n - 1), E - b)] if b else [])
            out.append(imp(m, n, E - 1, I, "girth8-rect/" + f, [d + f, d + "certify/encode.py"], 1, [(r["cnf_sha"], [PY, d + "certify/encode.py", m, n, E, "-o", "@"] + (["--rowmin", a, "--colmin", b] if a or b else []), None)]))
    return out

# ---- exact degree types / pairs (g8-b's encoders) ------------------------------------------------------------------------------------
def multisets(n, tot, lo, hi):
    def go(d, left, t, acc):
        if left == 0:
            if t == 0: yield acc
            return
        if d > hi or left * d > t or left * hi < t: return
        for k in range(left + 1):
            if k * d > t: break
            yield from go(d + 1, left - k, t - k * d, acc + ((d, k),) if k else acc)
    yield from go(lo, n, tot, ())
def parse(s): return tuple(sorted(tuple(map(int, p.split("x"))) for p in s.split(",")))
@recorded
def types(path, src, claimed, enc, rowmin):
    m, n, e = map(int, re.findall(r"\d+", os.path.basename(path))); R = rows(path)
    ok = {parse(r["type"]): r for r in R if good(r["cnf_sha"], r["proof_sha"], r["verdict"])}
    # colmin is read off the list itself: the least degree that occurs.  The list must then be complete for that colmin.
    lo = min((t[0][0] for t in ok), default=1); want = set(multisets(n, e, lo, m))
    if set(ok) == want and not claimed: progress.append((src + "/" + os.path.basename(path), m, n, "complete, but the thread's certified.csv does not claim this cell: not used")); return []
    if set(ok) != want or not want:
        (defects if claimed else progress).append((src + "/" + os.path.basename(path), m, n, "types: %d of %d verified" % (len(want & set(ok)), len(want)))); return []
    return [imp(m, n, e - 1, ([((m, n - 1), e - lo)] if lo else []) + ([((m - 1, n), e - rowmin)] if rowmin else []), src + " types", [path, enc], len(want),
                [(r["cnf_sha"], [PY, enc, m, n, r["type"], "@", "--rowmin", rowmin], None) for r in ok.values()])]
BALL = os.path.dirname(os.path.abspath(__file__)) + "/ball"                            # ball.py, encode_loc.py, encode_type.py of g8-b 06ece44
def balls(path):
    """{(D,R): [records]} for pairs whose ball cases are complete: for one root, every index 0..N-1 is verified, with N recomputed here from ball.types"""
    S = {}
    for r in rows(path):
        if good(r["cnf_sha"], r["proof_sha"], r["verdict"]): D, R, root, k, _ = r["type"].split("|"); S.setdefault((D, R, root), {})[int(k)] = r
    if not S: return {}
    N = sub("""import json,sys
from ball import types
from encode_type import parse
print(json.dumps([len(types(parse(D),parse(R),root)[0]) for D,R,root in json.loads(sys.argv[1])]))""", BALL, json.dumps(list(S))); out = {}
    for (k, v), n in zip(S.items(), N):
        if n and set(v) == set(range(n)): out[parse(k[0]), parse(k[1])] = [(v[q], k, q) for q in range(n)]
        elif not n: defects.append(("balls", path, k, "a root class with no ball: impossible for a non-empty class"))
    return out
@recorded
def pairs(path, src, claimed, enc):
    """conclusion holds as soon as every pair surviving F1-F3 for the PROVED bounds is in the ledger; chain.py decides that ('pairs' key).
    A pair may be verified directly, by a complete set of balls (balls_*.csv next to pairs_*.csv), or in g8-chain/pairs/hard_m_n_e.csv."""
    m, n, e = map(int, re.findall(r"\d+", os.path.basename(path))); ok = {}; reg = []; files = [path, enc]; hard = os.path.dirname(BALL) + "/pairs/hard_%d_%d_%d.csv" % (m, n, e); nc = 0
    def plain(R): reg.extend((r["cnf_sha"], [PY, enc, m, n, r["type"].split("|")[0], "@", "--rows", r["type"].split("|")[1]], None) for r in R)
    for r in rows(path):
        if good(r["cnf_sha"], r["proof_sha"], r["verdict"]): D, R = r["type"].split("|"); ok[parse(D), parse(R)] = r
    plain(ok.values()); nc += len(ok)
    for r in rows(hard):
        if (int(r["m"]), int(r["n"]), int(r["e"])) != (m, n, e) or not good(r["cnf_sha"], r["proof_sha"], r["verdict"]): continue
        D, R = map(parse, r["type"].split("|")); new = [k for k in ((D, R), (R, D) if m == n else (D, R)) if k not in ok]          # square cells: the transpose is the same graph problem
        if new: plain([r]); nc += 1; files.append(hard)
        for k in new: ok[k] = r
    bp = path.replace("/pairs_", "/balls_"); new = {k: v for k, v in balls(bp).items() if k not in ok} if os.path.exists(bp) else {}
    if new: files += [bp] + [BALL + "/" + f for f in ("ball.py", "encode_loc.py", "encode_type.py")]
    for k, v in new.items():
        ok[k] = v[0][0]; nc += len(v); reg += [(r["cnf_sha"], [PY, BALL + "/ball.py", "cnf", m, n, D, R, root, q, "@"], None) for r, (D, R, root), q in v]
    if not claimed: progress.append((src + "/" + os.path.basename(path), m, n, "%d pairs verified, cell not claimed by the thread: not used" % len(ok))); return []
    return [imp(m, n, e - 1, [], src + " pairs", sorted(set(files)), nc, reg, pairs=ok, shape=(m, n, e))]
def g8b(root):
    d = root + "/research/campaign/g8-b/"; out = []; cl = {key(int(r["m"]), int(r["n"])) for r in rows(d + "certified.csv")}
    cc = {key(int(r["m"]), int(r["n"])) for r in rows(d + "conditional/conditional.csv")}
    for p in sorted(glob.glob(d + "types_*.csv")):
        a = list(map(int, re.findall(r"\d+", os.path.basename(p)))); out += types(p, "g8-b", key(*a[:2]) in cl, d + "encode_type.py", 2 if a[:2] == [16, 16] else 0)
    for p in sorted(glob.glob(d + "conditional/pairs_*.csv")): a = list(map(int, re.findall(r"\d+", os.path.basename(p)))); out += pairs(p, "g8-b", key(*a[:2]) in cc, LOC)
    return out
def coord(root, enc):
    out = []
    for d in sorted(glob.glob(root + "/research/campaign/g8-m14") + glob.glob(root + "/research/campaign/g8-hard*")):
        s = os.path.basename(d); cl = {key(int(r["m"]), int(r["n"])) for f in ("certified.csv", "conditional.csv") for r in rows(d + "/" + f)}      # g8-m14 claims (14,16), (14,17) in its README
        for p in sorted(glob.glob(d + "/**/types_*.csv", recursive=True)): out += types(p, s, key(*map(int, re.findall(r"\d+", os.path.basename(p))[:2])) in ((14, 16), (14, 17)) if s == "g8-m14" else key(*map(int, re.findall(r"\d+", os.path.basename(p))[:2])) in cl, enc + "encode_type.py", 0)
        for p in sorted(glob.glob(d + "/**/pairs_*.csv", recursive=True)): out += pairs(p, s, key(*map(int, re.findall(r"\d+", os.path.basename(p))[:2])) in cl, LOC)
    return out

# ---- g8-a: rooted cubes ---------------------------------------------------------------------------------------------------------------
@recorded
def g8a(root):
    d = root + "/research/campaign/g8-a"
    J = sub("""import json,audit
cells,cubes=audit.load(); print(json.dumps([[c['m'],c['n'],c['bound'],used,cs] for c,used,cs in audit.replay(cells,cubes)]))""", d); out = []
    for m, n, b, used, cs in J:
        if not all(good(r["cnf_sha"], r["proof_sha"], r["verdict"]) for r in cs): defects.append(("g8-a", m, n, "bad cube row")); continue
        I = [(tuple(map(int, re.findall(r"\d+", q))), v) for q, v, _, _ in used]
        out.append(imp(m, n, b, I, "g8-a", [d + "/" + f for f in ("cells.jsonl", "cubes.jsonl", "encode_root.py", "driver.py", "audit.py")], len(cs), [(r["cnf_sha"], [PY, d + "/encode_root.py", *r["encode_args"].split(), ">"], None) for r in cs]))
    return out

# ---- g8-c: levels -----------------------------------------------------------------------------------------------------------------------
@recorded
def g8c(root):
    d = root + "/research/campaign/g8-c/"; out = []; lev = {}
    S_ = lambda t: ",".join(map(str, t)) or "-"
    names = sorted(os.path.basename(p)[:-7] for p in glob.glob(d + "levels/*_22_*_3.tsv.gz"))      # the two chains used are at n = 22
    if not names: return out
    want = sub("""import json,sys
from encode_root import subcases
from run_raw import TRIV
print(json.dumps([TRIV]+[[[str(a),','.join(map(str,b)) or '-',','.join(map(str,c)) or '-'] for a,b,c in subcases(*map(int,x.split('_')))] for x in sys.argv[1:]]))""", d, *names); triv = want.pop(0)
    for x, w in zip(names, want):
        R = [l.split("\t") for l in gzip.open(d + "levels/" + x + ".tsv.gz", "rt").read().splitlines()]; q = d + "raw/" + x + ".tsv.gz"
        raw = [l.split("\t") for l in gzip.open(q, "rt").read().splitlines() if l] if os.path.exists(q) else []
        hx = lambda r: r[6] == "VERIFIED" and good(r[3], r[4], OK)
        lev[tuple(map(int, x.split("_")))] = (R and [r[:3] for r in R] == w and all(map(hx, R)) and all(map(hx, raw)) and [r[:3] for r in raw] == [r[:3] for r in R if r[3] == triv], len(R), R)
    # peeling lemma: rows of degree <= 2 are deleted, so ex(m,n) >= k makes some level (m-i,n,k-2i,3) non-empty, i <= m-1; needs k-2(m-1) > n
    for (m, n) in ((15, 22), (16, 22)):
        e = {(15, 22): 56, (16, 22): 58}[m, n]; tot = 0; k = e; ok = e - 2 * (m - 1) > n; use = []
        for a in range(m, 0, -1):
            if k <= n + a * a // 4:
                L = lev.get((a, n, k, 3)); ok &= bool(L and L[0]); tot += L[1] if L else 0; use += [((a, n, k, 3), r) for r in L[2]] if L else []
            k -= 2
        if not ok: defects.append(("g8-c", m, n, "level list incomplete")); continue
        out.append(imp(m, n, e - 1, [], "g8-c", [d + "encode_root.py", d + "run_raw.py"] + sorted({d + s % l for l, r in use for s in ("levels/%d_%d_%d_%d.tsv.gz", "raw/%d_%d_%d_%d.tsv.gz")}), tot, [(r[3], None, ("g8c", d, l, r[:3])) for l, r in use]))
    return out

# ---- g8-d ----------------------------------------------------------------------------------------------------------------------------------
def g8d(root):
    d = root + "/research/campaign/g8-d/"; out = []
    with traced() as rd: R = {r["case"]: r for r in rows(d + "cases.csv") if good(r["cnf_sha"], r["proof_sha"], r["verdict"])}
    cl = {(int(r["m"]), int(r["n"])) for r in rows(d + "certified.csv")}
    # covers proved in g8-d/README.md, with the exact arguments they allow
    COV = {(16, 16, 47): ["16_16_reg", "16_16_D4", "16_16_D5up"], (20, 20, 62): ["20_20"]}
    for (m, n, g), cs in COV.items():
        if not all(c in R for c in cs): defects.append(("g8-d", m, n, "case missing")); continue
        I = []; E = g + 1; ok = True
        for c in cs:
            o = dict(x[2:].split("=") for x in R[c]["encode_args"].split() if "tree" not in x); tr = [tuple(map(int, x[7:].split(","))) for x in R[c]["encode_args"].split() if "tree" in x]
            ok &= [int(R[c][k]) for k in ("m", "n", "edges")] == [m, n, E]
            # 16_16_reg assumes minimum degree 3 as a case distinction; the root/rowmax options are fixed below
            ok &= {k: v for k, v in o.items() if k not in ("rowmin", "colmin")} == {"16_16_reg": {}, "16_16_D4": dict(root="4", rowmax="4"), "16_16_D5up": dict(rootge="5"), "20_20": dict(rowmax="4", colmax="4", root="4")}[c]
            ok &= (o["rowmin"], o["colmin"]) == {"16_16_D4": ("2", "2"), "16_16_D5up": ("2", "2")}.get(c, ("3", "3"))
            a = 2 if m == 16 else 3; I += [((m - 1, n), E - a), ((m, n - 1), E - a)] + [((m - s, n - t), E + s + t - 1 - k) for s, t, k in tr]
        if not ok: defects.append(("g8-d", m, n, "case arguments differ from the proved cover")); continue
        out.append(imp(m, n, g, I, "g8-d", [d + "cases.csv", d + "encode_root.py"], len(cs), [(R[c]["cnf_sha"], [PY, d + "encode_root.py", m, n, E, "@", *R[c]["encode_args"].split()], None) for c in cs], read=rd))
    for f, rm in (("17_18_53", 2), ("18_18_55", 3), ("18_19_57", 3), ("19_19_59", 3), ("19_20_61", 3), ("20_20_63", 3)):
        out += types(d + "types_" + f + ".csv", "g8-d", key(*map(int, f.split("_")[:2])) in cl, d + "encode_type.py", rm)
    return out

# ---- g8-e -----------------------------------------------------------------------------------------------------------------------------------
def g8e(root):
    d = root + "/research/campaign/g8-e"
    with traced() as got: J = sub("""import json,check,run_cert as R
o=[]
for name,m,L,W,am,dp in check.ROOTS:
    rules=[tuple(map(int,r.split(':'))) for r in am.replace('+',',').split(',') if r]
    o.append([name,m,L,W,[c for x in dp for c in check.NEED[x]],[[str(D),'-'.join(map(str,p)),f"{m} {L} {W} {D} {'-'.join(map(str,p))} --gamma"+(f' --amin {am}' if am else '')] for D,p in R.cover(m,L,W,rules)]])
print(json.dumps(o))""", d); out = []; cl = {(int(r["m"]), int(r["n"])) for r in rows(d + "/certified.csv")}
    for name, m, L, W, need, want in J:
        with traced() as rd: R = {(r["D"], r["parts"], r["args"]): r for r in rows(f"{d}/cases/{name}.csv") if good(r["cnf_sha"], r["proof_sha"], r["verdict"])}
        miss = [w for w in want if tuple(w) not in R]
        if not miss and (m, L) not in cl: progress.append(("g8-e/" + name, m, L, "complete, not in certified.csv: not used")); continue
        if miss: (defects if (m, L) in cl else progress).append(("g8-e/" + name, m, L, "%d of %d cases verified" % (len(want) - len(miss), len(want)))); continue
        out.append(imp(m, L, 2 * L + W - 1, [((a, b), v) for a, b, v in need], "g8-e", [f"{d}/cases/{name}.csv", d + "/encode_pts.py", d + "/run_cert.py", d + "/check.py"], len(want), read=got | rd, regen=
                       [(R[tuple(w)]["cnf_sha"], [PY, d + "/encode_pts.py", *w[2].split()[:5], "@", *w[2].split()[5:]], None) for w in want]))
    return out

# ---- g8-theory (separate referee: see ../g8-d/theory-referee) --------------------------------------------------------------------------------
RECB = """import json,sys,prof,penc,tenc
class B:                                     # only the recorded assumptions may be used: anything else raises KeyError
    def __init__(s,a): s.d={(x,y):v for x,y,v in a}
    def __call__(s,m,n): return 0 if min(m,n)<=0 else s.d[min(m,n),max(m,n)]
T=lambda p: tuple(map(tuple,p)); L=[json.loads(l) for l in open('implications.jsonl')]
def setup(i):
    r=L[i]; m,n,K=r['m'],r['n'],r['ub']+1; U=B(r['assumes']); a,b=K-U(m-1,n),K-U(m,n-1); return r,(n,m,K,b,a) if r['side']=='c' else (m,n,K,a,b),U
"""
@recorded
def g8theory(root, d=None, src="g8-theory"):
    d = d or root + "/research/campaign/g8-theory"
    if not os.path.exists(d + "/implications.jsonl"): return []
    J = sub(RECB + """
from concurrent.futures import ProcessPoolExecutor
def f(i):
    r,z,U=setup(i)
    try:
        ok=z[3]>=1 and z[4]>=1 and [r['amin'],r['bmin']]==[z[3],z[4]]; P={T(x) for x in prof.profiles(*z,U,r['mode'])[1]} if ok else set()
        whole={T(x['profile']) for x in r['profiles'] if 'rows' not in x}; sp={}
        for x in r['profiles']:
            if 'rows' in x: sp.setdefault(T(x['profile']),set()).add(tuple(x['rows']))
        miss=[p for p in P if p not in whole and not (p in sp and {tuple(q) for q in prof.row_splits(*z,U,r['mode'],p)}<=sp[p])]
        return [ok and not miss,'%d profiles missing'%len(miss)]
    except KeyError as e: return [False,'uses the unrecorded bound %s'%e]
if __name__=='__main__':
    with ProcessPoolExecutor(3) as e: print(json.dumps(list(e.map(f,range(len(L))))))
""", d); out = []; L = [json.loads(l) for l in open(d + "/implications.jsonl")]
    for i, (ok, msg) in enumerate(J):
        r = L[i]; rs = r["profiles"]; m, n = r["m"], r["n"]
        if not all(good(x["cnf_sha"], x.get("proof_sha"), x.get("verdict")) for x in rs): ok, msg = False, "a profile is not verified"
        if not ok: defects.append((src, m, n, "implication %d: %s" % (i + 1, msg))); continue
        out.append(imp(m, n, r["ub"], [((a, b), v) for a, b, v in r["assumes"]], src, ["%s/implications.jsonl#%d" % (d, i + 1)] + [d + "/" + f for f in ("prof.py", "penc.py", "tenc.py")], len(rs), [(x["cnf_sha"], None, ("th", d, i, k)) for k, x in enumerate(rs)]))
    return out

# ---- g8-hard (thread zar): Farkas certificates + SAT steps ----------------------------------------------------------------------------------
AUDITED = os.path.dirname(os.path.abspath(__file__)) + "/.audited"      # passes of audit.py by content hash of every file involved; chain.py --hashes all without --cache ignores it
def plain_opts(d, t):
    """only options the reviewed code (88d2be5) knows: b, c.  Class caps (k) and root caps (r) came later and need their own review"""
    return all(set(x.get("opt") or "") <= set("bc") for x in rows(d + "ad_%s.csv" % t))
def g8hard(root, d=None, src="g8-hard", use=lambda d, t: True):
    """cells of certified.csv.  The thread's audit.py is run with G8BOUNDS = the cell's input file (minimal_m_n.csv), so it uses these inputs and their deletion closure only.
    It re-checks every Farkas certificate in integers, needs a certificate for every degree pair, and counts a SAT step only if its row says `s VERIFIED UNSAT` and the
    regenerated CNF has the recorded hash.  Accepted: last line AUDIT PASS, and a 64-hex proof hash in every such row."""
    d = d or root + "/research/campaign/g8-hard/"; out = []
    for r in rows(d + "certified.csv"):
        if r["family"] != "g8": continue
        m, n, g = int(r["m"]), int(r["n"]), int(r["ex_at_most"]); t = "%d_%d_%d" % (m, n, g + 1); inp = d + r["assumes"]
        if not use(d, t): continue
        files = closure([p if os.path.exists(p) or not os.path.exists(p + ".gz") else p + ".gz" for p in (d + f % t for f in ("ad_%s.csv", "farkas_%s.jsonl", "pairfar_%s.jsonl"))] + [inp, d + "assumes_%d_%d.csv" % (m, n)] + [d + "audit.py"])
        with traced() as rd: q = [x for x in rows(d + "ad_%s.csv" % t) if x["verdict"] == OK]; rows(inp)
        if not os.path.exists(inp) or open(inp, newline="").readline().strip() != "m,n,ex_at_most": defects.append((src, m, n, "input file must have exactly the header m,n,ex_at_most")); continue     # bounds.py would prefer a column `ex`
        if key(*map(int, re.findall(r"\d+", os.path.basename(inp))[:2])) != key(m, n): defects.append((src, m, n, "input file of another cell")); continue
        if not all(good(x["cnf_sha"], x["proof_sha"], x["verdict"]) for x in q): defects.append((src, m, n, "bad row in ad_%s.csv" % t)); continue
        hs = lambda f: hashlib.sha256(open(f, "rb").read()).hexdigest(); k = "%s %d %d %d %s" % (os.path.realpath(d), m, n, g + 1, os.path.basename(inp)); old = {}
        for l in open(AUDITED) if AUDITED and os.path.exists(AUDITED) else (): x = json.loads(l); old[x["cell"]] = x
        x = old.get(k)
        if x and all(os.path.exists(f) and hs(f) == h for f, h in x["files"].items()): o = [x["line"], "AUDIT PASS"]; got = set(x["files"])
        else:
            x = None
            with traced() as got: o = child([PY, "audit.py", str(m), str(n), str(g + 1), "3"], d, G8BOUNDS=inp).stdout.strip().splitlines()
        if o[-1:] != ["AUDIT PASS"]: defects.append((src, m, n, "audit.py: " + " | ".join(o[-2:]))); continue
        if AUDITED and not x: open(AUDITED, "a").write(json.dumps(dict(cell=k, line=o[-2], files={f: hs(f) for f in sorted(got)})) + "\n")
        out.append(imp(m, n, g, [((int(x["m"]), int(x["n"])), int(x["ex_at_most"])) for x in rows(inp)], src, files, len(q), audit=o[-2], read=got | rd))
    return out

# ---- cells with mixed routes (g8-b lp/certified_mixed.csv) -------------------------------------------------------------------------------------
# Every degree pair allowed by the cell's inputs must have one of these, else the cell is not used:
#   LP          a Farkas certificate accepted by the reviewed audit.chk (88d2be5), root types only from ad_*.csv rows with an equal CNF hash, or from LEMMA_TYPE;
#   pair CNF    a verified row D|R of g8-b's conditional/pairs_*.csv or of pairs/hard_*.csv here (encode_loc.py --rows; depends on no bound);
#   ball split  all balls of one root verified, their number recomputed (conditional/balls_*.csv);
#   LEMMA_PAIR  a whole pair refuted by g8-e.
# A lemma is used only if g8-e's own case list, generated by g8-e's code, is completely verified.  The routes are found here; g8-b's coverage_*.csv is not read.
P_ = lambda s: tuple(sorted(tuple(map(int, p.split("x"))) for p in s.split(",")))
LEMMA_TYPE = {(23, 28, 85): [("4x16,3x7", "4x1,3x27", "col", 4, "3:3.3 3:3.3 3:3.3 3:3.3", "r23_28")]}
LEMMA_PAIR = {(24, 27, 85): [("4x13,3x11", "4x4,3x23", "col4/run_24_27.csv")], (24, 26, 83): [("4x11,3x13", "4x5,3x21", "col4/run_24_26.csv")]}
REG_E = "import sys;sys.path.insert(0,sys.argv[1]);import %s as X;X.write(sys.argv[3],*X.build(*eval(sys.argv[2])))"
def evidence(root, w, R, C):
    """(files, records) of a g8-e lemma, or None if its case list is not completely verified"""
    d = root + "/research/campaign/g8-e/" + w.split("/")[0]
    if w == "r23_28":                      # statement: rows 4x16,3x7, columns 4x1,3x27, all rows of the size-4 column of degree 3 (r23_28/PROOF.md)
        want = {"-".join(map(str, x)) or "x": x for x in map(tuple, sub("import json,enc; print(json.dumps([list(x) for x in enc.orbits()]))", d))}; f = d + "/cases.csv"
        have = {r["low_second_level"]: r for r in rows(f) if good(r["cnf_sha"], r["proof_sha"], r["verdict"])}; mod = "enc"; arg = {k: (v,) for k, v in want.items()}
    else:                                  # col4/PROOF.md: columns 3^x 4^y, all root types with a large score
        rs = [q for q, k in P_(R) for _ in range(k)]; y = dict(P_(C))[4]; rs = [int(x.split("x")[0]) for x in R.split(",") for _ in range(int(x.split("x")[1]))]
        want = {" ".join("%d.%d" % tuple(x) for x in t): tuple(map(tuple, t)) for t in sub("import json,sys,enc4; print(json.dumps(enc4.roots(json.loads(sys.argv[1]),int(sys.argv[2]))))", d, json.dumps(rs), str(y))}; f = root + "/research/campaign/g8-e/" + w
        have = {r["type"]: r for r in rows(f) if r["pair"] == "%s@%d" % (R, y) and good(r["cnf_sha"], r["proof_sha"], r["verdict"])}; mod = "enc4"; arg = {k: (rs, y, v) for k, v in want.items()}
    if not want or not set(want) <= set(have): return None
    return [f, d + "/%s.py" % mod], [(have[k]["cnf_sha"], [PY, "-c", REG_E % mod, d, repr(arg[k]), "@"], None) for k in want]
MIX = """import csv,hashlib,json,os,sys
from collections import defaultdict,Counter
import audit,bounds
from run_rooted import dimacs
from rooted import build
m,n,e=map(int,sys.argv[1:4]); lem=json.loads(sys.argv[4]); t='%d_%d_%d'%(m,n,e); H=audit.H; dead=defaultdict(dict); ms=lambda s:[list(x) for x in sorted(Counter(s).items())]
J=lambda p:[json.loads(l) for l in open(p)] if os.path.exists(p) else []
if os.path.exists(H+'/ad_%s.csv'%t):
    for r in csv.DictReader(open(H+'/ad_%s.csv'%t)):
        if r['verdict']=='s VERIFIED UNSAT': dead[int(r['pair'])][r['side'],int(r['D']),r['type']]=(r['cnf_sha'],r.get('opt') or '')
rq=bounds.table(m,n,e); rt=[list(x) for x in zip(*rq)]; ok=[]; used=0
from multiprocessing import get_context
with get_context('fork').Pool(2) as pool:
    for q in pool.imap_unordered(audit.chk,[(m,n,e,tuple(z[0]),tuple(z[1]),z[2],{},[],z[3] if len(z)>3 else 'nbhd') for z in J(H+'/pairfar_%s.jsonl'%t)],chunksize=50):
        if q[2]=='ok': ok.append((q[:2],0))
for z in J(H+'/farkas_%s.jsonl'%t):
    p=tuple(z['R']),tuple(z['C']); D=dict(dead[z['pair']]); L=0
    for R,C,side,d,ty,w in lem:
        if [ms(p[0]),ms(p[1])]==[R,C]:
            assert (side,d,ty) not in D; T=tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in ty.split()); L+=1      # audit.chk compares a hash for every removed type; for the lemma it is made here
            D[side,d,ty]=(hashlib.sha256(dimacs(*(build(list(p[0]),list(p[1]),d,T,rq) if side=='row' else build(list(p[1]),list(p[0]),d,T,rt))).encode()).hexdigest(),'')
    q=audit.chk((m,n,e)+p+(z['y'],D,z.get('steps',[]),'nbhd'))
    if q[2]=='ok': ok.append((p,L)); used+=q[3]-L
P=audit.all_pairs(m,n,e)
print(json.dumps(dict(all=[[ms(a),ms(b)] for a,b in P],lp=[[ms(p[0]),ms(p[1]),l] for p,l in ok],used=used)))
"""
def mix_run(d, m, n, e, lem, inp, F):
    """output of MIX, or an error text.  Cached like audit.py in g8hard: the entry counts only if every file that was read has the same content now; not used by --hashes all without --cache"""
    hs = lambda f: hashlib.sha256(open(f, "rb").read()).hexdigest(); k = "mixed %s %d %d %d %s %s" % (os.path.realpath(d), m, n, e, os.path.basename(inp), hashlib.sha256((MIX + lem).encode()).hexdigest()); x = None
    for l in open(AUDITED) if AUDITED and os.path.exists(AUDITED) else ():
        y = json.loads(l)
        if y["cell"] == k: x = y
    if AUDITED: F.discard(os.path.realpath(AUDITED))          # the cache is no evidence; what counts is the list of files in it, checked by content below
    if x and all(os.path.exists(f) and hs(f) == h for f, h in x["files"].items()): F |= set(x["files"]); return json.loads(x["line"])
    with traced() as got: q = child([PY, "-c", MIX, str(m), str(n), str(e), lem], d, G8BOUNDS=inp, timeout=7200)
    if q.returncode: return q.stderr.strip()[-200:]
    F |= got; o = q.stdout.splitlines()[-1]; r = json.loads(o)
    if AUDITED and not any(f.startswith(("LINK ", "PROGRAM ", CHILD)) for f in got): open(AUDITED, "a").write(json.dumps(dict(cell=k, line=o, files={f: hs(f) for f in sorted(got)})) + "\n")
    return r
AUDIT_SPLIT = ("27_27_92", "28_29_99", "29_29_101", "28_30_101", "27_30_99", "28_32_106", "29_30_104", "31_32_113")          # cells whose open pairs come from the audit thread's largest-root splits
EXTRA = {}                               # t -> further input files, when one pair of the cell was closed with a list of bounds of its own
LIVECHK = """import os,sys
P0=os.path.abspath('liveown.py'); src=open(P0).read(); __file__=P0; lg_=sys.argv[-1]; sys.argv=sys.argv[:-1]
exec(src[:src.index("if int(AA[8]):")])
led={}
for l in open(lg_):
    r=l.strip().split(';')
    if len(r)>=7 and r[6]=='s VERIFIED UNSAT': led[r[0],r[1],int(r[2])]=r
import hashlib
bad=0; seen=set()
for v,k,K in todo:
    r=led.get((*v,k)); seen.add((*v,k)); y=next(q[3] for q in J['steps'] if (q[0],q[1])==v); bad+=r is None or not (r[3]==y[1]==hashlib.sha256(cnf_own(K,v).text().encode()).hexdigest())
print('LIVECHK',t,'pair',PK,'steps',len(J['steps']),'CNFs',len(todo),len(seen),'wrong',bad,'PASS' if fin() and not bad else 'OPEN')
"""
def audit_split(aroot, d, t, open_):
    """pairs of open_ closed by the audit thread's splits (audit/lp-referee/MAXROOT.md), with records and files.
    max_T_K_S.json: ordered list of the root types of side S of pair K, each with an integer certificate or left to a CNF; maxsat_T_K_S.csv: the CNFs.  The audit's maxcheck.py is run on the cell's own input list
    (d/minimal_m_n.csv): list of types complete and ordered, every certificate, every CNF hash.  Here in addition: verdict and both hashes of each row, and in a square cell the transposed pair (same graphs, the bounds are symmetric)."""
    L = aroot + "/research/campaign/audit/lp-referee/"; m, n, e = map(int, t.split("_")); T = {}; files = []; nc = 0; P = lambda s: tuple(sorted(collections.Counter(s).items()))
    if not os.path.exists(L + "gaps_%s.json" % t): return T, files, nc
    for K, (r, c) in enumerate(json.load(open(L + "gaps_%s.json" % t))):
        k = (P(r), P(c)); kt = (k[1], k[0])
        if k in T or not (k in open_ or (m == n and kt in open_)): continue
        for s in (0, 1):
            f = L + "max_%s_%d_%d.json" % (t, K, s); g = L + "maxsat_%s_%d_%d.csv" % (t, K, s)
            if not os.path.exists(f): continue
            z = json.load(open(f)); left = {o[2] for o in z["order"] if o[4] is None}; R = {l.split(";")[0]: l.strip().split(";") for l in open(g)} if os.path.exists(g) else {}
            # types split into 2^k cubes (maxcube.py: the finished CNF plus k unit clauses, all sign patterns): every cube verified, all hashes rebuilt by maxcube.py check
            h = L + "maxcube_%s_%d_%d.csv" % (t, K, s); Q = {}; cubed = {}
            for x in (l.strip().split(";") for l in open(h)) if os.path.exists(h) else ():
                if len(x) >= 7 and x[0] in left and x[0] not in R and good(x[3], x[4], x[6]): Q.setdefault((x[0], int(x[1])), set()).add(int(x[2]))
            cubed = {y: b for (y, b), v in Q.items() if v == set(range(2 ** b))}
            if not all(q in cubed or q in R and len(R[q]) >= 5 and good(R[q][1], R[q][2], R[q][4]) for q in left): continue
            if cubed:
                q = child([PY, "maxcube.py", d.rstrip("/"), str(m), str(n), str(e), "check", str(K), str(s)], L); w = re.search(r"^types closed by cubes: (\[.*\])$", q.stdout.strip())
                if q.returncode or not w or not all((y, b) in ast.literal_eval(w[1]) for y, b in cubed.items()): continue
            q = child([PY, "maxcheck.py", d.rstrip("/"), str(m), str(n), str(e), str(K), str(s)], L)
            # maxcheck.py does not know cubes and says FAIL for these types; they have no row in maxsat, so the count of good rows shows that every other type is in order
            w = re.search(r"^%s pair %d side \w+ types (\d+) LP certificates ok (\d+) SAT rows ok (\d+) (PASS|FAIL .*)$" % (t, K), q.stdout.strip())
            if q.returncode or not w or tuple(map(int, w.groups()[:3])) != (len(z["order"]), len(z["order"]) - len(left), len(left) - len(cubed)) or (w[4] == "PASS") != (not cubed): continue
            files += [f, L + "maxcheck.py"] + ([g] if len(left) > len(cubed) else []) + ([h, L + "maxcube.py"] if cubed else []); nc += len(left) - len(cubed) + sum(2 ** b for b in cubed.values()); T[k] = "audit split"
            if m == n: T[kt] = "audit split"
            break
        f = L + "maxties_%s_%d.json" % (t, K); g = L + "maxsat_%s_%d_0.csv" % (t, K)
        if k not in T and m == n and k == kt and os.path.exists(f) and os.path.exists(g):        # MAXROOT.md "Ties": R = C, a refuted type leaves the list of both sides; maxties.py check replays all steps and rebuilds the hashes
            z = json.load(open(f)); R = {l.split(";")[0]: l.strip().split(";") for l in open(g)}; S = [x[0] for x in z["steps"] if x[1] == "S"]
            if (P(z["R"]), P(z["C"])) != k or not all(q in R and len(R[q]) >= 5 and good(R[q][1], R[q][2], R[q][4]) for q in S): continue
            q = child([PY, "maxties.py", d.rstrip("/"), str(n), str(e), str(K), "check"], L); w = re.search(r"^%s pair %d replay: steps (\d+) types (\d+) left \[\] PASS$" % (t, K), q.stdout.strip())
            if q.returncode or not w or int(w[1]) != len(z["steps"]) or int(w[2]) != len(z["steps"]): continue
            files += [f, g, L + "maxties.py", L + "max_%s_%d_0.json" % (t, K)]; nc += len(S); T[k] = "audit ties"
        f = L + "maxtwo_%s_%d.json" % (t, K)
        if k not in T and os.path.exists(f):                             # MAXROOT.md "Two sets" (audit) = TWOSIDE.md (g10-c): own type lists for rows and columns, any degree pair; maxtwo.py check replays all steps and rebuilds the hashes
            z = json.load(open(f)); g = {s: L + "maxsat_%s_%d_%d.csv" % (t, K, i) for i, s in enumerate(("row", "col"))}; R = {(s, l.split(";")[0]): l.strip().split(";") for s in g if os.path.exists(g[s]) for l in open(g[s])}; S = [(x[0], x[1]) for x in z["steps"] if x[2] == "S"]
            if (P(z["R"]), P(z["C"])) != k or not all(q in R and len(R[q]) >= 5 and good(R[q][1], R[q][2], R[q][4]) for q in S): continue
            q = child([PY, "maxtwo.py", d.rstrip("/"), str(m), str(n), str(e), str(K), "check"], L); w = re.search(r"^%s pair %d replay: steps (\d+) PASS$" % (t, K), q.stdout.strip())
            if q.returncode or not w or int(w[1]) != len(z["steps"]): continue
            files += [f, L + "maxtwo.py"] + sorted({g[x[0]] for x in S}); nc += len(S); T[k] = "audit two sets"
            if m == n: T[kt] = "audit two sets"
        f = L + "maxlive_%s_%d.json" % (t, K); g = L + "maxlive_%s_%d.csv" % (t, K)
        if k not in T and os.path.exists(f) and os.path.exists(L + "maxlive.py"):          # g8-c's MAXLIVE.md: "Two sets" with step Q, a CNF that also says "every vertex has a type in the list after the first k steps".  Its check replays all steps and rebuilds the hashes
            z = json.load(open(f)); h = {s: L + "maxsat_%s_%d_%d.csv" % (t, K, i) for i, s in enumerate(("row", "col"))}; sp = lambda p: [l.strip().split(";") for l in open(p)] if os.path.exists(p) else []
            R = {(s, r[0]): r[1:5] for s in h for r in sp(h[s]) if len(r) >= 5}; V = {(r[0], r[1], int(r[2])): r[3:7] for r in sp(g) if len(r) >= 7 and r[6] == OK}      # the last verified row counts, as in maxlive.py
            S = [(x[0], x[1]) for x in z["steps"] if x[2] == "S"]; Q_ = [(x[0], x[1], x[3][0]) for x in z["steps"] if x[2] == "Q"]
            if (P(z["R"]), P(z["C"])) != k or not all(q in R and good(R[q][0], R[q][1], R[q][3]) for q in S) or not all(q in V and good(V[q][0], V[q][1], V[q][3]) for q in Q_) or not {x[2] for x in z["steps"]} <= {"S", "P", "Q"}: continue
            q = child([PY, "maxlive.py", ".", d.rstrip("/"), str(m), str(n), str(e), str(K), "check"], L); w = re.search(r"^%s pair %d replay: steps (\d+) \{[^{}]*\} PASS$" % (t, K), q.stdout.strip())
            if q.returncode or not w or int(w[1]) != len(z["steps"]): continue
            files += [f, L + "maxlive.py"] + ([g] if Q_ else []) + sorted({h[x[0]] for x in S}); nc += len(S) + len(Q_); T[k] = "live types"
        f = L + "live_%s_%d.json" % (t, K); g = L + "live_%s_%d.csv" % (t, K); b = L + "bounds_live_%s_%d/minimal_%d_%d.csv" % (t, K, m, n)
        if k not in T and all(map(os.path.exists, (f, g, b, L + "livegen.py"))):          # the same steps P and R by g10-c's livegen.py, CNFs in its own encoding, with an own list of bounds, which becomes part of the cell's inputs
            z = json.load(open(f)); V = {(r[0], r[1], int(r[2])): r for r in (l.strip().split(";") for l in open(g)) if len(r) >= 7 and r[6] == OK}; Q_ = [(x[0], x[1], x[3][0]) for x in z["steps"] if x[2] == "R"]
            if (P(z["R"]), P(z["C"])) == k and {x[2] for x in z["steps"]} <= {"P", "R"} and all(q in V and good(V[q][3], V[q][4], V[q][6]) for q in Q_) and open(b, newline="").readline().strip() == "m,n,ex_at_most":
                q = child([PY, "livegen.py", ".", os.path.dirname(b), str(m), str(n), str(e), str(K), "check"], L); w = re.search(r"^%s pair %d replay: steps (\d+) \{[^{}]*\} PASS$" % (t, K), q.stdout.strip())
                if not q.returncode and w and int(w[1]) == len(z["steps"]):
                    files += [f, g, b, L + "livegen.py"]; nc += len(Q_); T[k] = "live types, any root"; EXTRA.setdefault(t, []).append(b)
                    if m == n: T[kt] = T[k]
        D7 = L + "final_%s_%d/" % (t, K); f7 = D7 + "pair_%s_%d_final.json" % (t, K); b = D7 + "b/minimal_%d_%d.csv" % (m, n)
        if k not in T and k == kt and m == n and os.path.exists(f7) and os.path.exists(b):      # g10-a's final7.py (SUBV.md): steps P and R, then single root types refuted by the types of some neighbours of the root (all cases, LP or CNF), then LP steps; R = C, so every removal holds on both sides
            z = json.load(open(f7)); B = json.load(open(D7 + "live_%s_%d.json" % (t, K)))["steps"][:z["k1"]]; V = {(r[0], r[1], int(r[2])): r for r in (l.strip().split(";") for l in open(D7 + "live_%s_%d.csv" % (t, K))) if len(r) >= 7 and r[6] == OK}; Q_ = [(x[0], x[1], x[3][0]) for x in B if x[2] == "R"]; ok = (P(z["R"]), P(z["C"])) == k and all(q in V and good(V[q][3], V[q][4], V[q][6]) for q in Q_); vf = []; ns = 0
            for ty, gr in z["V"]:
                g7 = D7 + "subv_%s_%d_%s" % (t, K, ty.replace(":", "").replace(".", "").replace(" ", "_")); j = json.load(open(g7 + ".json")); vf += [g7 + ".json", g7 + ".csv"]; ld = {(int(r[0]), r[1]): r for r in (l.strip().split(";") for l in open(g7 + ".csv")) if len(r) >= 5 and r[4] == OK}
                need_ = [(i, x["sha"]) for i, x in enumerate(j["subs"]) if not x.get("end")]; ns += len(need_); ok = ok and all(q in ld and good(ld[q][1], ld[q][2], ld[q][4]) for q in need_)
            q = child([PY, "final7.py", L.rstrip("/"), "b", str(m), str(n), str(e), str(K), "check"], D7) if ok else None
            if ok and not q.returncode and re.search(r"^%s pair %d LP steps at the end %d .* PAIR PASS$" % (t, K, len(z["P"])), q.stdout, re.M) and q.stdout.count("PASS") == len(z["V"]) + 2:
                files += [f7, b, D7 + "live_%s_%d.json" % (t, K), D7 + "live_%s_%d.csv" % (t, K)] + [D7 + x for x in ("final7.py", "subv.py", "livegen_s.py")] + vf; nc += len(Q_) + ns; T[k] = "types of neighbours"; EXTRA.setdefault(t, []).append(b)
        g = L + "liverun_%s_%d.csv" % (t, K)
        if k not in T and os.path.exists(f):                                 # steps P and R (root of any type, all vertices with types in the list of state k), made by the audit's liverun.py.  Replay: its liveown.py, without solving; CNF hashes against the ledger here
            z = json.load(open(f)); V = {(r[0], r[1], int(r[2])): r for r in (l.strip().split(";") for l in (open(g) if os.path.exists(g) else ())) if len(r) >= 7 and r[6] == OK}; Q_ = [(x[0], x[1], x[3][0]) for x in z["steps"] if x[2] == "R"]
            if (P(z["R"]), P(z["C"])) != k or not {x[2] for x in z["steps"]} <= {"P", "R"} or not all(q in V and good(V[q][3], V[q][4], V[q][6]) for q in Q_): continue
            q = child([PY, "-c", LIVECHK, d.rstrip("/"), str(m), str(n), str(e), str(K), ".", "1", "0", g if Q_ else os.devnull], L); w = re.search(r"^LIVECHK %s pair %d steps (\d+) CNFs (\d+) (\d+) wrong 0 PASS$" % (t, K), q.stdout.strip(), re.M)
            if q.returncode or not w or tuple(map(int, w.groups())) != (len(z["steps"]), len(Q_), len(Q_)): continue
            files += [f, L + "liveown.py"] + ([g] if Q_ else []); nc += len(Q_); T[k] = "live types, any root"
            if m == n: T[kt] = T[k]
    return {k: v for k, v in T.items() if k in open_}, files, nc
def mixed(root, d, eroot, src="g8-b mixed", claims="certified_mixed.csv", aroot=None):
    """d: folder with g8-b's lp/ data and the reviewed code.  Files are recorded per cell.  certified_mixed.csv only says which cells to try; pair ledgers are pinned line by line,
    since a line can only add a proof"""
    out = []; tt = lambda x: tuple(tuple(q) for q in x)
    for r in rows(d + claims):
        if r["family"] != "g8": continue
        m, n, g = (int(r[k]) for k in ("m", "n", "ex_at_most")); e = g + 1; t = "%d_%d_%d" % (m, n, e); inp = d + (r["assumes"] if r["assumes"].endswith(".csv") else "minimal_%d_%d.csv" % (m, n))
        if os.path.basename(inp) not in ("minimal_%d_%d.csv" % (m, n), "assumes_%d_%d.csv" % (m, n)): defects.append((src, m, n, "input file of another cell")); continue
        if not os.path.exists(inp) or open(inp, newline="").readline().strip() != "m,n,ex_at_most": defects.append((src, m, n, "input file must have exactly the header m,n,ex_at_most")); continue
        if not plain_opts(d, t): defects.append((src, m, n, "cap options are not reviewed")); continue
        with traced() as F0: q = [x for x in rows(d + "ad_%s.csv" % t) if x["verdict"] == OK]
        if not all(good(x["cnf_sha"], x["proof_sha"], x["verdict"]) for x in q): defects.append((src, m, n, "bad row in ad_%s.csv" % t)); continue
        with traced() as F:
            lem = [x for x in LEMMA_TYPE.get((m, n, e), ())]; q = mix_run(d, m, n, e, json.dumps([[P_(x[0]), P_(x[1]), *x[2:]] for x in lem]), inp, F)
            if isinstance(q, str): defects.append((src, m, n, q)); continue
            want = {(tt(a), tt(b)) for a, b in q["all"]}; T = {}; reg = []; files = [d + "audit.py", inp] + [d + f % t for f in ("ad_%s.csv", "farkas_%s.jsonl", "pairfar_%s.jsonl") if os.path.exists(d + f % t)]; nc = q["used"]; ev = set()
            for a, b, l in q["lp"]: T[tt(a), tt(b)] = "LP" if not l else "LP+lemma"; ev |= {x[5] for x in lem if l and (P_(x[0]), P_(x[1])) == (tt(a), tt(b))}
            for f in (root + "/research/campaign/g8-b/conditional/pairs_%s.csv" % t, os.path.dirname(LOC) + "/pairs/hard_%s.csv" % t):
                for i, x in enumerate(rows(f), 2):
                    if not good(x["cnf_sha"], x["proof_sha"], x["verdict"]): continue
                    D, R = x["type"].split("|"); k = (P_(R), P_(D))
                    if k in want and k not in T: T[k] = "pair CNF"; nc += 1; files += ["%s#%d" % (f, i), LOC]; reg.append((x["cnf_sha"], [PY, LOC, m, n, D, "@", "--rows", R], None))
            bp = root + "/research/campaign/g8-b/conditional/balls_%s.csv" % t; bu = False       # complete ball splits (ball.py, refereed); the file is pinned as a whole
            for (D, R), v in (balls(bp) if os.path.exists(bp) else {}).items():
                if (R, D) in want and (R, D) not in T:
                    T[R, D] = "ball split"; bu = True; nc += len(v); reg += [(x["cnf_sha"], [PY, BALL + "/ball.py", "cnf", m, n, z[0], z[1], z[2], q, "@"], None) for x, z, q in v]
            if bu: files += [bp] + [BALL + "/" + f for f in ("ball.py", "encode_loc.py", "encode_type.py")]
            ex_ = []
            if aroot and t in AUDIT_SPLIT:
                EXTRA.pop(t, None); x = audit_split(aroot, d, t, want - set(T)); ex_ = EXTRA.get(t, []); T.update(x[0]); files += x[1]; nc += x[2]
            for R, C, w in LEMMA_PAIR.get((m, n, e), ()):
                k = (P_(R), P_(C))
                if k in want and k not in T: T[k] = "lemma"; ev.add(w)
            bad = None
            for R, C, w in [(x[0], x[1], x[5]) for x in lem] + list(LEMMA_PAIR.get((m, n, e), ())):
                if w not in ev: continue
                z = evidence(eroot, w, R, C)
                if z is None: bad = "lemma %s: case list not completely verified" % w; continue
                files += z[0]; reg += z[1]; nc += len(z[1])
        if not bu: F -= {os.path.realpath(bp)} | {f for f in F if os.path.realpath(f).startswith(os.path.realpath(BALL) + "/")}
        F -= {os.path.realpath(root + "/research/campaign/g8-b/conditional/pairs_%s.csv" % t), os.path.realpath(os.path.dirname(LOC) + "/pairs/hard_%s.csv" % t)}
        if not want: progress.append((src, m, n, "no degree pair passes the deletion test: plain vertex deletion, left to rule D of chain.py")); continue
        miss = want - set(T)
        if bad or miss or not want: (progress if aroot else defects).append((src, m, n, bad or "%d of %d degree pairs without a proof" % (len(miss), len(want)))); continue        # with an audit split: not claimed until complete
        out.append(imp(m, n, g, [((int(x["m"]), int(x["n"])), int(x["ex_at_most"])) for y in [inp] + ex_ for x in rows(y)], src, files, nc, reg, read=F | F0, routes={k: list(T[p] for p in want).count(k) for k in sorted(set(T.values()))}))
    return out

# ---- cells put together from several threads (g8-b/assembly) ------------------------------------------------------------------------------------
# LP certificates and root types with the thread zar's audit.chk (class caps k and root caps r included, reviewed for (26,34)); every other degree pair needs a complete case split of g8-e: PROOF4 (C) or PROOF5 (U).
# assemble.py of g8-b is not used.  Which split may close which pair is decided here by split_fits(), from the statements in PROOF4.md and PROOF5.md; the list of splits below only says what to try.
ASSEMBLED = {(26, 29, 94): [("C", "4x16,3x10@7"), ("U", "26,8,92,3,1,0")], (26, 30, 96): [("C", "4x18,3x8@6"), ("C", "5x1,4x16,3x9@6"), ("C", "5x2,4x14,3x10@6"), ("U", "26,6,96,2,0,5")]}
CHK = """import csv,json,os,re,sys
from collections import defaultdict,Counter
import audit
m,n,e=map(int,sys.argv[1:4]); t='%d_%d_%d'%(m,n,e); H=audit.H; dead=defaultdict(dict); ms=lambda s:[list(x) for x in sorted(Counter(s).items())]
J=lambda p:[json.loads(l) for l in open(p)] if os.path.exists(p) else []
for i,r in enumerate(csv.DictReader(open(H+'/ad_%s.csv'%t))):
    q=(r['side'],int(r['D']),r['type'])
    if r['verdict']=='s VERIFIED UNSAT' and q not in dead[int(r['pair'])]: dead[int(r['pair'])][q]=(r['cnf_sha'],r.get('opt') or '',i)
W=[(m,n,e,tuple(z[0]),tuple(z[1]),z[2],{},[],z[3] if len(z)>3 else 'nbhd') for z in J(H+'/pairfar_%s.jsonl'%t)]; k=len(W)
W+=[(m,n,e,tuple(z['R']),tuple(z['C']),z['y'],dead[z['pair']],z.get('steps',[]),'nbhd') for z in J(H+'/farkas_%s.jsonl'%t)]
from multiprocessing import get_context
with get_context('fork').Pool(2) as pool: Z=pool.map(audit.chk,W,chunksize=20)
assert all(tuple(z[0])==w[3] and tuple(z[1])==w[4] for z,w in zip(Z,W))
print(json.dumps(dict(all=[[ms(a),ms(b)] for a,b in audit.all_pairs(m,n,e)],lp=[[ms(z[0]),ms(z[1]),z[3] if i>=k else 0] for i,z in enumerate(Z) if z[2]=='ok'],bad=[str(z[2]) for z in Z if z[2]!='ok'])))
"""
def split_fits(kind, cell, R, C, e):
    """does the statement of the split exclude every graph with row degrees R and column degrees C ({degree: number}) and e edges?"""
    M = sum(R.values()); assert e == sum(k * v for k, v in R.items()) == sum(k * v for k, v in C.items())
    if kind == "C":                        # PROOF4: exactly these row degrees (3 or more), columns of size 3 and y of size 4
        r, y = cell.split("@"); return R == dict(P_(r)) and min(R) >= 3 and set(C) <= {3, 4} and C.get(4, 0) == int(y)
    m, y, E, top5, mark, smin = map(int, cell.split(","))            # PROOF5: M points of degree 3..5, at most top5 of degree 5, y lines of size 4, `mark` lines of size 2, the others of size 3, E edges without the marked line
    if M != m or min(R) < 3 or max(R) > 5 or R.get(5, 0) > top5 or not set(C) <= {2, 3, 4} or C.get(4, 0) != y or C.get(2, 0) != mark or mark not in (0, 1) or e - 2 * mark != E: return False
    return smin == 0 or (mark == 0 and 2 * (4 * y - R.get(3, 0)) > y * (smin - 1))          # the scores of the y lines add up to 2(4y - n3) or more, so one of them reaches smin
GEN_C = "import json,runC as X;R=X.R;print(json.dumps([[X.name(c),repr(c)] for c in X.conf6.configs(R,X.Y)]))"
GEN_U = "import json,runU as X;print(json.dumps([[X.name(c),repr(c)] for c in X.confU.cases(X.M,X.Y,mark=bool(X.MK),smin=X.SM)]))"
GEN_W = "import json,sys,runW as X;M={' '.join(''.join(map(str,s)) for s in P):P for P in X.confU.meets(X.y,5,X.CAP)};assert (X.y,X.CAP,X.SM)==(8,6,5);print(json.dumps({w:[[X.name(c),repr(c)] for c in X.cases(M[w])] for w in json.loads(sys.argv[1])}))"
REG_C = "import sys;sys.path.insert(0,sys.argv[1]);import encC as X,enc4;R,y,c=eval(sys.argv[2]);enc4.write(sys.argv[3],*X.build(R,y,c))"
REG_U = "import sys;sys.path.insert(0,sys.argv[1]);import encU as X,enc4;(M,y,E,t,k),c=eval(sys.argv[2]);enc4.write(sys.argv[3],*X.build(M,y,E,t,c,mark=bool(k)))"
REG_V = REG_U.replace("import encU as X", "import encV as X").replace(",mark=bool(k)))", "))"); assert "encV" in REG_V and "mark" not in REG_V
def d8_void(c, M, y, E, cap):
    """PROOF5, Lemma D8, own code: root r of largest score B that meets no other size-4 line, taken only if no line that meets another one has score B.  The sum of deg - 3 over all points of H is E - 3M; is there room for it?"""
    S, r, rd = c; on = collections.Counter(l for s in S for l in s); fan = lambda l: sum(len(s) - 1 for s in S if l in s)
    if r in on or min(rd) < 3: return False
    B = sum(2 * (d - 3) for d in rd); free = M - (4 * y - sum(len(s) - 1 for s in S)); assert B <= cap and free >= 0; room = sum(d - 3 for d in rd) + 2 * free          # a point on no size-4 line has degree 5 or less
    for l in range(y):
        if l != r:
            b = B - 1 if l in on else B
            if b < fan(l): return False                                  # such a case cannot occur either, but the lemma does not say so
            room += (b - fan(l)) // 2
    return room < E - 3 * M
def split_done(eroot, kind, cell, files, no2=False):
    """(files, records) of a complete split, or (None, text).  Every row for the cell in every file counts: a verdict SAT, or two CNF hashes for one case, makes the split unusable.
    no2 (PROOF5, Lemma D0): cases with a root point of H-degree 2 are left out; the caller has checked the bound that this needs"""
    d = eroot + "/research/campaign/g8-e/col4"; key_, ck = ("case", "cell") if kind == "U" else ("conf", "pair"); w = cell[:-2] if kind == "U" and cell.endswith(",0") else cell; H = {}; have = set(); HV = {}; used = []
    code = {"C": GEN_C, "U": GEN_U}[kind]; q = child([PY, "-c", code, "none.csv", "--check", w], d, timeout=7200)
    if q.returncode: return None, "case list: " + q.stderr.strip()[-150:]
    L = json.loads(q.stdout.splitlines()[-1]); want = dict(L)
    if not L or len(want) != len(L): return None, "case list empty or with equal names"
    if no2:                                                              # a case is (pattern, root line, degrees of its four points)
        want = {k: c for k, c in want.items() if 2 not in ast.literal_eval(c)[2]}
        if not want: return None, "no case left"
    for f in files:
        with (gzip.open if f.endswith(".gz") else open)(f, "rt", newline="") as h: T = list(csv.DictReader(h))
        V = bool(re.search(r"_V(_|\.)", os.path.basename(f)))           # tables of runV.py: same case names, other CNFs (encV.py, Lemma D7); newer rows have the label V in the cell too
        R = [r for r in T if r.get(ck) in ((w, w + ",V") if V else (w,)) and r.get(key_)]; used += [f] if R else []
        for r in R:
            if (r["verdict"] or "").startswith("SAT"): return None, "SAT row for case " + r[key_]
            if not good(r["cnf_sha"], r["proof_sha"], r["verdict"]): continue
            if (HV if V else H).setdefault(r[key_], r["cnf_sha"]) != r["cnf_sha"]: return None, "two CNF hashes for case " + r[key_]
            if not V: have.add(r[key_])
    nw = 0; viaV = set()
    if no2 and cell == "26,8,92,3,1,0" and not set(want) <= have:        # PROOF5, Lemma D6: with D0, some size-4 line has score >= 5, so all cases of a pattern may be replaced by its cases with such a root (runW.py), same CNF maker
        pt = lambda k: k.split(" |")[0]; bad = {pt(k) for k in set(want) - have}; q = child([PY, "-c", GEN_W, json.dumps(sorted(bad))], d, timeout=7200)
        if q.returncode: return None, "case list of Lemma D6: " + q.stderr.strip()[-150:]
        for P0, L in json.loads(q.stdout.splitlines()[-1]).items():
            assert P0 in bad and all(pt(k) == P0 for k, c in L)
            # Lemma D7: the root may be taken as a line of LARGEST score; each listed case is then refuted by its CNF of runW.py or by the stronger one of runV.py
            L = [(k, c) for k, c in L if k in have or k in HV or not d8_void(ast.literal_eval(c), 26, 8, 92, 6)]
            if {k for k, c in L} <= have | set(HV): want = {k: c for k, c in want.items() if pt(k) != P0}; want.update(L); nw += 1; viaV |= {k for k, c in L} - have
    if not set(want) <= have | viaV: return None, "%d of %d cases verified%s" % (len(set(want) & (have | viaV)), len(want), ", %d patterns by Lemma D6" % nw if nw else "")
    if kind == "C": r, y = cell.split("@"); a = lambda c: "([%s],%s,%s)" % (",".join(x for x, k in (q.split("x") for q in r.split(",")) for _ in range(int(k))), y, c); reg = REG_C
    else: a = lambda c: "((%s),%s)" % (",".join(cell.split(",")[:5]), c); reg = REG_U
    return used + [d + "/%s.py" % f for f in (("conf6", "encC", "enc4", "runC", "run4") if kind == "C" else ("confU", "encU", "enc4", "runU", "run4") + (("runW",) if nw else ()) + (("encV", "runV") if viaV else ()))], [(HV[k], [PY, "-c", REG_V, d, a(c), "@"], None) if k in viaV else (H[k], [PY, "-c", reg, d, a(c), "@"], None) for k, c in want.items()]
def split_ledgers(eroot, more):
    """tables of case splits: g8-e's col4/run_*.csv, and *run_*.csv, *_U_*.csv, also gzipped, in the further folders"""
    return sorted(set(glob.glob(eroot + "/research/campaign/g8-e/col4/run_*.csv")) | {f for x in more for g in ("run_*.csv", "*_U_*.csv", "*_W_*.csv", "coord_[VW].csv", "run_*.csv.gz", "*_U_*.csv.gz", "*_W_*.csv.gz") for f in glob.glob(x + "/" + g)})
def assembled(d, m, n, e, inp, eroot, more=(), src="assembly"):
    """d: folder with the LP data of g8-b's assembly/m_n and the reviewed code of g8-hard; inp: the bounds; more: folders with further CSV files of the splits"""
    t = "%d_%d_%d" % (m, n, e)
    if open(inp, newline="").readline().strip() != "m,n,ex_at_most": defects.append((src, m, n, "input file must have exactly the header m,n,ex_at_most")); return []
    with traced() as F:
        if not all(good(x["cnf_sha"], x["proof_sha"], x["verdict"]) for x in rows(d + "ad_%s.csv" % t) if x["verdict"] == OK): defects.append((src, m, n, "bad row in ad_%s.csv" % t)); return []
        q = child([PY, "-c", CHK, str(m), str(n), str(e)], d, G8BOUNDS=inp, timeout=7200)
        if q.returncode: defects.append((src, m, n, q.stderr.strip()[-200:])); return []
        z = json.loads(q.stdout.splitlines()[-1]); tt = lambda x: tuple(tuple(q) for q in x); want = {(tt(a), tt(b)) for a, b in z["all"]}; T = {(tt(a), tt(b)): "SAT types" if k else "LP" for a, b, k in z["lp"]}; nc = sum(k for a, b, k in z["lp"] if (tt(a), tt(b)) in want)
        if z["bad"]: defects.append((src, m, n, "certificates refused: %d, first: %s" % (len(z["bad"]), z["bad"][0]))); return []
        fs = split_ledgers(eroot, more); reg = []; files = [inp]; said = []; miss = want - set(T)
        for kind, cell in ASSEMBLED[m, n, e]:
            hit = [k for k in miss if split_fits(kind, cell, dict(k[0]), dict(k[1]), e)]
            if not hit: continue
            no2 = False
            if kind == "U" and cell.split(",")[4] == "1":                # Lemma D0: a row of degree 3 on the size-2 column; without the two, (m-1) x (n-1) with e - 4 edges is left.  Both ends then have degree 4 or more, and no degree 2 is left in H
                no2 = any(int(x["ex_at_most"]) < e - 4 and key(int(x["m"]), int(x["n"])) == key(m - 1, n - 1) for x in rows(inp))
            a, b = split_done(eroot, kind, cell, fs, no2)
            if a is None: said.append("%s %s: %s" % (kind, cell, b)); continue
            files += a; reg += b; nc += len(b); miss -= set(hit); T.update({k: "split %s %s" % (kind, cell) for k in hit})
        F -= {os.path.realpath(f) for f in fs} - {os.path.realpath(f) for f in files}
    if miss or not want: progress.append((src, m, n, "%d of %d degree pairs without a proof; %s" % (len(miss), len(want), "; ".join(said)))); return []
    return [imp(m, n, e - 1, [((int(x["m"]), int(x["n"])), int(x["ex_at_most"])) for x in rows(inp)], src, files, nc, reg, read=F, routes={k: list(T[p] for p in want).count(k) for k in sorted({T[p] for p in want})})]

# ---- g8-m26-29 (no referee yet) ------------------------------------------------------------------------------------------------------------
def m26(root):
    d = root + "/research/campaign/g8-m26-29"; out = []; cl = {key(int(r["m"]), int(r["n"])) for r in rows(d + "/certified.csv")}
    for p in sorted(glob.glob(d + "/cases_*.csv")):
        M, N, E = map(int, re.findall(r"\d+", os.path.basename(p))[-3:]); r2 = 0; c2 = 1 if key(M, N) == (26, 29) else 0
        if key(M, N) == (26, 29) and M > N: r2, c2 = c2, r2
        with traced() as got: want = sub("""import json,sys
from run_root import name,cases
print(json.dumps([name(c) for c in cases(*map(int,sys.argv[1:]))]))""", d, *map(str, (M, N, E, r2, c2)))
        with traced() as rd: R = {(r["shape"], r["sizes"]) for r in rows(p) if good(r["cnf_sha"], r["proof_sha"], r["verdict"])}
        miss = [w for w in want if tuple(w) not in R]
        if miss: (defects if key(M, N) in cl else progress).append(("g8-m26-29", M, N, "%d of %d cases verified" % (len(want) - len(miss), len(want)))); continue
        if key(M, N) not in cl: progress.append(("g8-m26-29", M, N, "complete, not in certified.csv: not used")); continue
        a, b = (3, 3) if not (r2 or c2) else (3, 2); I = [((M - 1, N), E - a), ((M, N - 1), E - b)] + ([((26, 27), 89)] if c2 or r2 else [])
        out.append(imp(M, N, E - 1, I, "g8-m26-29", [p, d + "/shapes.py", d + "/encode_root.py"], len(want), read=got | rd))
    return out
