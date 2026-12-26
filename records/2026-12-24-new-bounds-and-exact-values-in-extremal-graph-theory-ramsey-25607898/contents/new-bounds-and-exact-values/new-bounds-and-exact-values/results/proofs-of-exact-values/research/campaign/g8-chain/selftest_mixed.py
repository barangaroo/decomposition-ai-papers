#!/usr/bin/env python3
"""Damage a copy of g8-b's (23,28)<=84 (LP, pair CNFs, g8-e lemma) in one way at a time; adapters.mixed must refuse it.  selftest_mixed.py WORK   (WORK: a checkout made by chain.py)"""
import json, os, shutil, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
import adapters as A
A.AUDITED = None; W = os.path.abspath(sys.argv[1]); C = "/research/campaign/"; B, E = W + "/claude_exact-g8-b", os.path.dirname(os.path.abspath(__file__)) + "/lemmas"; T = "23_28_85"
sw = lambda a, b: lambda s: s.replace(a, b, 1)
def line(k, f):                                       # edit line k (from 1)
    def g(s): L = s.split("\n"); L[k - 1] = f(L[k - 1]); return "\n".join(x for x in L if x is not None)
    return g
bad = lambda x: x.replace(A.OK, "TIMEOUT"); P = "b" + C + "g8-b/conditional/pairs_%s.csv" % T; L = "b" + C + "g8-b-lp/"; R = "e" + C + "g8-e/r23_28/cases.csv"
def hexa(x): i = next(q for q in x.split(",") if A.HEX.match(q)); return x.replace(i, "a" * 64)
def mult(x): z = json.loads(x); assert z[2][1][1]; z[2][1][1] = 0; return json.dumps(z)          # number 1 matters in this certificate; three of its 15 multipliers are redundant
# pair 6 (rows 4x16,3x7) has one route only; pair 3 (4x17,3x5,2x1) also has a plain CNF proof in pairs/hard_23_28_85.csv, so damage to its LP route alone is rightly harmless
TESTS = [("undamaged", None, None), ("LP certificate dropped", L + "pairfar_%s.jsonl" % T, line(7, lambda x: None)), ("LP multiplier changed", L + "pairfar_%s.jsonl" % T, line(7, mult)),
         ("pair CNF verdict changed", P, line(106, bad)), ("pair CNF row removed", P, line(108, lambda x: None)), ("pair CNF renamed to another pair", P, line(110, sw("5x2", "5x9"))), ("SAT type verdict changed", L + "ad_%s.csv" % T, line(2, bad)), ("SAT type hash changed", L + "ad_%s.csv" % T, line(3, hexa)),
         ("SAT type without proof hash", L + "ad_%s.csv" % T, line(3, lambda x: ",".join("" if i == 5 else q for i, q in enumerate(x.split(","))))), ("pair CNF without proof hash", P, line(106, lambda x: __import__("re").sub(r",([0-9a-f]{64}),[0-9a-f]{64},", r",\1,,", x))),
         ("cap option in a row", L + "ad_%s.csv" % T, line(5, lambda x: x + "k")), ("lemma case not verified", R, line(4, bad)), ("lemma case removed", R, line(9, lambda x: None)), ("lemma proof hash of the empty file", R, line(3, lambda x: ",".join(q if i != 3 else A.EMPTY for i, q in enumerate(x.split(","))))),
         ("input weakened by one", L + "minimal_23_28.csv", sw("23,27,82", "23,27,83")), ("input removed", L + "minimal_23_28.csv", sw("21,26,76\n", "")), ("bound too strong", L + "certified_mixed.csv", sw("23,28,84", "23,28,83")), ("adaptive certificate dropped", L + "farkas_%s.jsonl" % T, line(2, lambda x: None))]
def go(i):
    name, f, ed = TESTS[i]; t = tempfile.mkdtemp(); A.defects.clear()
    for k, r in (("b", B), ("e", E)):
        for q in ("g8-b/conditional", "g8-b-lp") if k == "b" else ("g8-e/r23_28",): shutil.copytree(r + C + q, t + "/" + k + C + q)
        if k == "b": shutil.copytree(r + "/research/results", t + "/" + k + "/research/results")
    c = t + "/" + L + "certified_mixed.csv"; s = open(c).read().splitlines(True); open(c, "w").write(s[0] + "".join(l for l in s if l.startswith("g8,23,28")))
    if f: s = open(t + "/" + f).read(); u = ed(s); assert u != s, name; open(t + "/" + f, "w").write(u)
    I = A.mixed(t + "/b", t + "/" + L, t + "/e"); d = list(A.defects); shutil.rmtree(t); return name, len(I), d
def warm():
    """cache of mix_run: filled on good data, then data changed in place"""
    t = tempfile.mkdtemp(); A.AUDITED = t + "/cache"; res = []
    for k, r, q in (("b", B, "g8-b/conditional"), ("b", B, "g8-b-lp"), ("e", E, "g8-e/r23_28")): shutil.copytree(r + C + q, t + "/" + k + C + q)
    shutil.copytree(B + "/research/results", t + "/b/research/results"); c = t + "/" + L + "certified_mixed.csv"; s = open(c).read().splitlines(True); open(c, "w").write(s[0] + "".join(l for l in s if l.startswith("g8,23,28")))
    def run(): A.defects.clear(); return len(A.mixed(t + "/b", t + "/" + L, t + "/e")), len(open(A.AUDITED).readlines())
    res += [run(), run()]; f = t + "/" + L + "pairfar_%s.jsonl" % T; s = open(f).read(); open(f, "w").write(line(7, mult)(s)); res.append(run()); open(f, "w").write(s); res.append(run())
    I = A.mixed(t + "/b", t + "/" + L, t + "/e"); res.append(any("cache" in x for x in I[0]["files"])); shutil.rmtree(t); A.AUDITED = None
    return res
if __name__ == "__main__":
    n = 0
    with ProcessPoolExecutor(3) as ex:
        for name, k, d in ex.map(go, range(len(TESTS))): ok = (k == 1 and not d) if name == "undamaged" else (k == 0 and bool(d)); n += not ok; print("%-36s %-7s %s" % (name, "ok" if ok else "MISSED", str(d[0][3])[-70:].replace("\n", " ") if d else ""), flush=True)
    r = warm(); ok = r == [(1, 1), (1, 1), (0, 2), (1, 3), False]; n += not ok; print("%-36s %-7s %s" % ("warm cache, certificate changed", "ok" if ok else "MISSED", r))          # third run: read again and refused; fourth: the newest entry is not the good one, so checked again
    sys.exit(n)
