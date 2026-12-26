"""variants.py m n ub VARIANT: which earlier encoder state could have produced a non-regenerating row? (one build per process)
Run under ulimit -v."""
import re, csv, hashlib, sys, types, regen
k = tuple(map(int, sys.argv[1:4])); v = sys.argv[4]
want = [r["cnf_sha"] for r in csv.DictReader(open(regen.G + "/bounds.csv")) if tuple(int(r[c]) for c in ("m","n","ub")) == k][0]
src = open(regen.G + "/enc2.py").read()
def cut(a, b, new=""):
    global src
    i = src.index(a); j = src.index(b, i); src = src[:i] + new + src[j:]
kw = {}
if "deg" in v: kw["root"] = "deg"
if "nosum" in v: cut("        o = total(enc, [w[1:whi + 1] for w in wg], P)", "    if profile is not None:")
if "nowhi" in v: cut("        if whi + 1 <= m - 1:", "        q, r = divmod(E, n)")
if "nolight" in v: cut("            for t in range(l2, min(l2 + 3, hi2)):", "            for s in range(2, stars + 1):")
if "nolow" in v: cut("        for t in range(lo, hi):\n            f =", "    # deletion of small trees")
if "notie" in v: cut("                    for u in range(max(2, rlo + 1), rhi + 1):", "        else:\n            for a in range(1, m):")
src = src.replace("HERE = os.path.dirname(os.path.abspath(__file__))", "HERE = %r" % regen.G)
mod = types.ModuleType("e2"); exec(compile(src, "e2", "exec"), mod.__dict__)
D = regen.deps[k]; miss = set()
def U(a, b):
    if (a, b) not in D: miss.add((a, b)); return a * b
    return D[a, b][0]
M = mod.build(k[0], k[1], k[2] + 1, U, **kw)
h = hashlib.sha256(("p cnf %d %d\n" % (M.enc.nv, len(M.enc.clauses))).encode())
for c in M.enc.clauses: h.update((" ".join(map(str, c)) + " 0\n").encode())
print(k, v, h.hexdigest()[:12], "want", want[:12], "MATCH" if h.hexdigest() == want else "", "unused", len(set(D) - set(M.used)), "missing", sorted(miss)[:5], "clauses", len(M.enc.clauses), flush=True)
