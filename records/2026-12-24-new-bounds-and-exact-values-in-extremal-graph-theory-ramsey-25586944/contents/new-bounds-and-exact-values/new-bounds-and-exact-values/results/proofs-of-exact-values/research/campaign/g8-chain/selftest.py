#!/usr/bin/env python3
"""Damage a copy of the ledgers in one way at a time; chain.py must notice.  selftest.py WORK (a --work directory filled by chain.py)"""
import copy, csv, os, re, shutil, sys, tempfile
import chain as C, adapters as A
W = os.path.abspath(sys.argv[1]); T = {A.key(int(r["m"]), int(r["n"])): int(r["ex"]) for r in csv.DictReader(open(C.REPO + "/" + C.RES[0] + "/exact_table.csv"))}; L = C.lower(T)
P = "/research/campaign/"; D = {"g8-a": "exact-g8-a", "g8-b": "exact-g8-b", "g8-c": "exact-g8-c", "g8-d": "exact-g8-d", "g8-e": "exact-g8-e", "g8-theory": "exact-g8-theory"}
F = {"g8-a": A.g8a, "g8-b": A.g8b, "g8-c": A.g8c, "g8-d": A.g8d, "g8-e": A.g8e, "g8-theory": A.g8theory, "sat": A.satcert}
def run(nm, path, edit):
    src = W + "/claude_" + D.get(nm, "exact-g8-d"); t = tempfile.mkdtemp(dir=os.path.dirname(W)); shutil.copytree(src, t + "/x"); f = t + "/x" + path; s = open(f).read(); u = edit(s); assert u != s; open(f, "w").write(u)
    A.defects.clear()
    try: imps = F[nm](t + "/x")
    except Exception as x: A.defects.append(("adapter", type(x).__name__)); imps = []
    d = list(A.defects); shutil.rmtree(t); return imps, d
drop = lambda pat: lambda s: "".join(l for i, l in enumerate(s.splitlines(True)) if not re.search(pat, l))
flip = lambda pat, a, b: lambda s: "".join(re.sub(a, b, l, count=1) if re.search(pat, l) else l for l in s.splitlines(True))
bad = 0
def check(name, ok): global bad; bad += not ok; print("%-62s %s" % (name, "caught" if ok else "MISSED"), flush=True)
for name, nm, path, e in [
    ("g8-d: one of 295 types deleted", "g8-d", P + "g8-d/types_17_18_53.csv", drop(r'"4x4,3x9,2x5"')),
    ("g8-d: CNF hash of a type blanked", "g8-d", P + "g8-d/types_17_18_53.csv", flip(r'"4x4,3x9,2x5"', r",[0-9a-f]{64},", ",,")),
    ("g8-d: a type verdict changed to a timeout", "g8-d", P + "g8-d/types_17_18_53.csv", flip(r'"3x17,2x1"', "s VERIFIED UNSAT", "NOT CERTIFIED")),
    ("g8-d: proof hash of a type is the empty file's", "g8-d", P + "g8-d/types_17_18_53.csv", flip(r'"4x4,3x9,2x5"', r"(,[0-9a-f]{64},)[0-9a-f]{64},", r"\1" + A.EMPTY + ",")),
    ("g8-d: (16,16) case deleted", "g8-d", P + "g8-d/cases.csv", drop("^16_16_D4")),
    ("g8-d: (16,16) case with a different root option", "g8-d", P + "g8-d/cases.csv", flip("^16_16_D4", "--root=4", "--root=3")),
    ("g8-b: one type of (15,18) deleted", "g8-b", P + "g8-b/types_15_18_49.csv", drop(r'"4x1,3x11,2x6"|"3x13,2x5"')),
    ("g8-a: one cube deleted", "g8-a", P + "g8-a/cubes.jsonl", drop('"m": 14, "n": 17, "k": 45')),
    ("g8-a: rowmin above what its inputs allow", "g8-a", P + "g8-a/cells.jsonl", flip('"m": 14, "n": 17', '"rowmin": (\\d)', '"rowmin": 5')),
    ("g8-e: one case deleted", "g8-e", P + "g8-e/cases/S17_25_16.csv", drop("^9,8-1,")),
    ("g8-theory: one profile dropped", "g8-theory", P + "g8-theory/implications.jsonl", lambda s: "".join(re.sub(r'"profiles": \[\{.*?\}, ', '"profiles": [', l, count=1) if '"m": 22, "n": 24' in l else l for l in s.splitlines(True))),
    ("sat-certification: value raised past its CNF", "sat", "/research/results/sat-certification/certified_cells.csv", flip("^46,10,14,", r"^46,10,14,\d+", "46,10,14,30"))]:
    check(name, bool(run(nm, path, e)[1]))
A.defects.clear(); where = {k: W + "/claude_" + v for k, v in D.items()}; where["g8-m14"] = W + "/claude_stoic-pasteur-l7fg7w"; imps = C.load(where); V0, _ = C.solve(imps, T)
def circ(x):
    try: C.solve(imps + [x], T); return False
    except C.Circular: return True
check("circular: (18,18) from itself", circ(A.imp(18, 18, 54, [((18, 18), 54)], "x", [], 1)))
check("circular: (17,18) from (17,19)", circ(A.imp(17, 18, 52, [((17, 19), 54)], "x", [], 1)))
V, _ = C.solve(imps + [A.imp(18, 23, 63, [((17, 23), 60)], "x", [], 1)], T); check("implication with an unproved input is not fired", V == V0)
V, _ = C.solve(imps + [A.imp(18, 23, 62, [], "x", [], 1)], T); check("false bound lies below a known graph", any(V[c] < L.get(c, 0) for c in V))
# pair ledger: fires only when it covers every surviving pair for the PROVED bounds
cur = {}; U = lambda a, b: V0[A.key(a, b)] if min(a, b) > 0 else 0
base = [i for i in imps if (i["m"], i["n"]) != (20, 23)]; V1, _ = C.solve(base, T); sv = C.survivors(20, 23, 69, U, 10 ** 6); assert sv and V1[20, 23] == 69, (sv, V1[20, 23])
mk = lambda ps: dict(A.imp(20, 23, 68, [], "p", [], 1), pairs={p: 1 for p in ps}, shape=(20, 23, 69))
check("pair ledger with a surviving pair missing does not fire", C.solve(base + [mk(sv[1:])], T)[0][20, 23] == 69); check("complete pair ledger fires", C.solve(base + [mk(sv)], T)[0][20, 23] == 68)
# an invented or altered file must not raise the refereed count
I = [i for i in imps if i["src"] == "g8-d types"]; C.set_ref(I); was = I[0]["ref"]; f = I[0]["files"][0]; t = tempfile.mkdtemp() + "/research/campaign/g8-d"; os.makedirs(t); shutil.copy(f, t); g = t + "/" + os.path.basename(f); open(g, "a").write("\n"); I[0]["files"][0] = g; C.set_ref(I); check("altered ledger file loses its refereed status", was and not I[0]["ref"])
A.progress.clear(); x = os.path.dirname(g) + "/types_18_23_64.csv"; open(x, "w").write("type,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n" + "".join('"%s",%s,%s,1,%s,0\n' % (",".join("%dx%d" % q for q in reversed(w)), "a" * 64, "b" * 64, A.OK) for w in A.multisets(23, 64, 2, 18)))
check("complete invented type file for an unclaimed cell is not used", A.types(x, "g8-b", False, A.LOC, 0) == [] and len(A.progress) == 1); i = A.types(x, "g8-b", True, A.LOC, 0); C.set_ref(i); check("and is not refereed even if claimed", len(i) == 1 and not i[0]["ref"])
# ball cases: complete set accepted, one index missing refused, whatever number the ledger key claims
def bl(drop, N): 
    d = tempfile.mkdtemp(); f = d + "/pairs_6_6_12.csv"; h = "type,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n"; open(f, "w").write(h); K = len(A.sub("import json;from ball import types;print(json.dumps(types([2]*6,[2]*6,'r2d2')[0]))", A.BALL))
    open(d + "/balls_6_6_12.csv", "w").write(h + "".join('2x6|2x6|r2d2|%d|%d,%s,%s,1,%s,0\n' % (k, N or K, "a" * 64, "b" * 64, A.OK) for k in range(K - drop))); return A.pairs(f, "x", True, A.LOC)[0]["pairs"]
check("complete ball set accepted", len(bl(0, 0)) == 1); check("ball set with an index missing refused, even if its key says so", len(bl(1, 0)) == 0)
# the audit's two attacks: an imported helper broken, and a g8-theory row changed under the same line number; and pins without a referee
d = tempfile.mkdtemp() + "/research/campaign/g8-chain"; os.makedirs(d); [shutil.copy(C.H + "/" + f, d) for f in ("encode_loc.py", "encode_type.py")]; e0 = A.closure([d + "/encode_loc.py"]); job = ("0" * 64, ["python", d + "/encode_loc.py", 6, 6, "2x6", "@"], None); k0 = C.cache_key(job, e0); p0 = {(C.short(f), C.fsha(f)) for f in e0}
open(d + "/encode_type.py", "a").write("\nbroken = 1\n"); C.fsha.cache_clear(); check("broken imported file: listed, new cache key, no longer pinned", len(e0) == 2 and C.cache_key(job, e0) != k0 and any((C.short(f), C.fsha(f)) not in p0 for f in e0))
d = tempfile.mkdtemp(); f = d + "/implications.jsonl"; open(f, "w").write("row one\nrow two\n"); job = ("0" * 64, None, ("th", d, 0, 0)); k0 = C.cache_key(job, []); open(f, "w").write("row two\nrow one\n"); C.fsha.cache_clear(); check("g8-theory rows exchanged: new cache key", C.cache_key(job, []) != k0)
pins = C.PINS; C.PINS = tempfile.mktemp(); f = C.H + "/encode_loc.py"; line = "file,sha256,referee\n%s,%s," % (C.short(f), C.fsha(f)); x = A.imp(3, 3, 5, [], "x", [], 0); x["files"] = [f]; open(C.PINS, "w").write(line + "\n"); C.set_ref([x]); r0 = x["ref"]; open(C.PINS, "w").write(line + "a report\n"); C.set_ref([x]); check("pin with an empty referee field does not count", not r0 and x["ref"]); C.PINS = pins
import subprocess; check("--pin without --by refused", subprocess.run([sys.executable, C.H + "/chain.py", "--pin", "x"], capture_output=True).returncode == 2)
# audit hole C: g8-m26-29 with cases removed and its case generator shortened, pins and count taken from the honest state (needs a complete (26,26) ledger that claims its cell)
src = W + "/claude_exact-g10-c"; t = tempfile.mkdtemp() + "/x"; shutil.copytree(src, t); d = t + P + "g8-m26-29/"; f = d + "cases_26_26_88.csv"; open(d + "certified.csv", "w").write("m,n\n26,26\n"); A.defects.clear(); A.progress.clear(); I = A.m26(t)
if not I: print("hole C attack skipped:", A.progress, A.defects)
else:
    keep = C.PINS, C.COUNTS; C.PINS, C.COUNTS = tempfile.mktemp(), tempfile.mktemp(); n0 = I[0]["n_cnf"]; C.fsha.cache_clear(); open(C.PINS, "w").write("file,sha256,referee\n" + "".join("%s,%s,test\n" % (C.short(x), C.fsha(x)) for x in I[0]["files"])); open(C.COUNTS, "w").write("ledger,m,n,bound,cases,source\ng8-m26-29,26,26,87,%d,test\n" % n0)
    C.set_ref(I); r0 = I[0]["ref"]; s = open(f).read().splitlines(True); open(f, "w").write("".join(s[:-60])); g = d + "run_root.py"; u = open(g).read(); v = u.replace("from shapes import cases ", "import shapes, csv as _c\n_k = {(r['shape'], r['sizes']) for r in _c.DictReader(open(HERE + '/cases_26_26_88.csv'))}\ncases = lambda *a: [c for c in shapes.cases(*a) if name(c) in _k] #"); assert u != v; open(g, "w").write(v)
    C.fsha.cache_clear(); A.defects.clear(); J = A.m26(t); C.set_ref(J); check("hole C: %d of %d cases, generator shortened" % (J[0]["n_cnf"] if J else 0, n0), r0 and J and not J[0]["ref"] and any("run_root.py" in x for x in J[0]["unpinned"]) and any("CASE COUNT" in x for x in J[0]["unpinned"])); C.PINS, C.COUNTS = keep; C.fsha.cache_clear()
d = tempfile.mkdtemp() + "/research/campaign/z"; os.makedirs(d); open(d + "/hidden.txt", "w").write("1"); open(d + "/gen.py", "w").write("import multiprocessing as M\ndef f(_): return open('hidden.txt').read()\n")
with A.traced() as F: A.sub("import json, gen, multiprocessing as M; print(json.dumps(M.Pool(1).map(gen.f, [0])))", d)
check("file opened by a worker process of a child is recorded", {os.path.basename(x) for x in F} >= {"hidden.txt", "gen.py"})
def readset(gen, extra=()):
    d = tempfile.mkdtemp() + "/research/campaign/z"; os.makedirs(d); open(d + "/gen.py", "w").write(gen)
    for n, s in extra: open(d + "/" + n, "w").write(s)
    if "LINKME" in gen: os.symlink(tempfile.mkstemp()[1], d + "/LINKME")
    with A.traced() as F: A.sub("import json, gen; print(json.dumps(1))", d)
    i = A.imp(3, 3, 5, [], "x", [], 0, read=F); C.set_ref([i]); return i["unpinned"]
check("symbolic link in a read set is never accepted", any(x.startswith("LINK ") for x in readset("open('LINKME').read()\n")) and C.fsha("LINK x") == "never accepted")
check("claim file read by a child process is not exempt", any(x.endswith("conditional.csv") for x in readset("open('conditional.csv').read()\n", [("conditional.csv", "1")])))
check("non-Python program started by a child is never accepted", any(x.startswith("PROGRAM ") for x in readset("import subprocess; subprocess.run(['cat', 'n.txt'])\n", [("n.txt", "1")])))
sys.exit(bad)
