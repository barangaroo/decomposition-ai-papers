#!/usr/bin/env python3
"""Damage a copy of zar's (23,32) cell in one way at a time; adapters.g8hard must refuse it.  selftest_hard.py WORK
WORK is a checkout made by chain.py, which puts zar's data together with the reviewed code in g8-hard-data."""
import os, re, shutil, sys, tempfile
import adapters as A
A.AUDITED = None; R = os.path.abspath(sys.argv[1]) + "/claude_exact-zar"; L = "/research/campaign/g8-hard-data/"; bad = 0
def go(f, ed):
    A.defects.clear(); t = tempfile.mkdtemp(); shutil.copytree(R, t + "/x"); c = t + "/x" + L + "certified.csv"; s = open(c).read().splitlines(True); open(c, "w").write(s[0] + "".join(l for l in s if l.startswith("g8,23,32")))
    if f: p = t + "/x" + L + f; s = open(p).read(); u = ed(s); assert u != s; open(p, "w").write(u)
    I = A.g8hard(None, t + "/x" + L, "g8-hard data", A.plain_opts); shutil.rmtree(t); return I
print("undamaged accepted", len(go(None, None)) == 1)
for name, f, ed in (("SAT verdict changed", "ad_23_32_94.csv", lambda s: s.replace(A.OK, "TIMEOUT", 1)), ("CNF hash changed", "ad_23_32_94.csv", lambda s: re.sub(r"[0-9a-f]{64}", "a" * 64, s, count=1)), ("proof hash of the empty file", "ad_23_32_94.csv", lambda s: re.sub(r"([0-9a-f]{64},)[0-9a-f]{64}", r"\1" + A.EMPTY, s, count=1)),
                    ("certificate dropped", "pairfar_23_32_94.jsonl", lambda s: s.split("\n", 1)[1]), ("input weakened by one", "minimal_23_32.csv", lambda s: s.replace("19,25,69", "19,25,70")), ("input removed", "minimal_23_32.csv", lambda s: s.replace("21,26,76\n", ""))):
    I = go(f, ed); ok = not I and bool(A.defects); bad += not ok; print("%-32s %s" % (name, "caught" if ok else "MISSED"), flush=True)
I = go("ad_23_32_94.csv", lambda s: s.rstrip("\n") + ",k\n"); bad += bool(I); print("%-32s %s" % ("option k (class caps) in a row", "MISSED" if I else "not used"))
# the audit's two holes
I = go("minimal_23_32.csv", lambda s: s.replace("m,n,ex_at_most", "m,n,ex_at_most,ex").replace("19,25,69", "19,25,99,69")); ok = not I and bool(A.defects); bad += not ok; print("%-32s %s" % ("extra column `ex` in the inputs", "caught" if ok else "MISSED"))
A.AUDITED = tempfile.mktemp(); assert len(go(None, None)) == 1 and len(open(A.AUDITED).read().splitlines()) == 1          # warm cache for (23,32)
def rename(cell):
    A.defects.clear(); t = tempfile.mkdtemp(); shutil.copytree(R, t + "/x"); d = t + "/x" + L; m, n, e = cell
    for f in ("ad_%s.csv", "farkas_%s.jsonl", "pairfar_%s.jsonl"): shutil.copy(d + f % "23_32_94", d + f % ("%d_%d_%d" % cell))
    for f in ("assumes_%d_%d.csv", "minimal_%d_%d.csv"): shutil.copy(d + f % (23, 32), d + f % (m, n))
    s = open(d + "certified.csv").read().splitlines(True)[0]; open(d + "certified.csv", "w").write(s + "g8,%d,%d,%d,x,x,x,minimal_%d_%d.csv\n" % (m, n, e - 1, m, n)); I = A.g8hard(None, t + "/x" + L, "g8-hard data", A.plain_opts); shutil.rmtree(t); return I
I = rename((26, 29, 94)); ok = not I and bool(A.defects); bad += not ok; print("%-32s %s" % ("warm cache, files under (26,29)", "caught" if ok else "MISSED"))
sys.exit(bad)
