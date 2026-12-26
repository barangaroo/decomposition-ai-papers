"""Ledger adapters for chain.py.  Each returns a list of implications (dicts):
  m,n,ub      conclusion ex(m,n) <= ub                 inputs  {(a,b): v}: needs ex(a,b) <= v (a<=b), all with a+b < m+n
  src         ledger                                    files   what it rests on; ref (set by chain.py) = every file has a pinned sha256 in refereed.csv
  n_cnf       number of CNF records, each with a 64-hex CNF hash, a 64-hex proof hash and the verdict `s VERIFIED UNSAT`
  regen       list of (cnf_sha, argv, cwd): argv writes the CNF to the path that replaces '@'
An incomplete case list in a ledger that CLAIMS the cell is a DEFECT; in a file no certified.csv claims, it is only 'in progress'.
Case lists are recomputed here.  Types and pairs: own enumeration (this file, ../g8-d/pair-referee/ref_pairs.py).  g8-a, g8-c, g8-e, g8-theory, m26:
the thread's own generator is run, because the list is defined by its written proof."""
import ast, csv, glob, gzip, hashlib, json, os, re, subprocess, sys, tempfile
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
        files = closure([d + f % t for f in ("ad_%s.csv", "farkas_%s.jsonl", "pairfar_%s.jsonl")] + [inp, d + "assumes_%d_%d.csv" % (m, n)] + [d + "audit.py"])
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
def mixed(root, d, eroot, src="g8-b mixed", claims="certified_mixed.csv"):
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
        if bad or miss or not want: defects.append((src, m, n, bad or "%d of %d degree pairs without a proof" % (len(miss), len(want)))); continue
        out.append(imp(m, n, g, [((int(x["m"]), int(x["n"])), int(x["ex_at_most"])) for x in rows(inp)], src, files, nc, reg, read=F | F0, routes={k: list(T[p] for p in want).count(k) for k in sorted(set(T.values()))}))
    return out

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
