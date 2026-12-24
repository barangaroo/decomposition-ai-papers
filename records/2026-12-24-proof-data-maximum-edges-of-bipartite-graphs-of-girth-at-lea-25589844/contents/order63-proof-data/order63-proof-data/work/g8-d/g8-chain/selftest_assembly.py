#!/usr/bin/env python3
"""Attacks on adapters.assembled (cells put together from LP data, root types and g8-e's case splits).   selftest_assembly.py DATA_26_30 EROOT [MORE ...]
DATA_26_30: folder with g8-b's assembly/26_30 (unpacked) and the reviewed code of g8-hard; EROOT: checkout with research/campaign/g8-e.  The splits that are not finished are switched off: the pair 5x2,4x14,3x10 is taken out of the list
of pairs, so that the undamaged data pass and every damage must be noticed."""
import csv, json, os, shutil, sys, tempfile
import adapters as A
D, E = map(os.path.abspath, sys.argv[1:3]); MORE = sys.argv[3:]; K = (26, 30, 96); t = "26_30_96"; OPEN = A.P_("5x2,4x14,3x10"); bad = 0; COL = "/research/campaign/g8-e/col4"; CSV = COL + "/run_26_30_C.csv"
P = lambda s: dict(A.P_(s))
for k, c, R, C, e, want in (("U", "26,8,92,3,1,0", "5x3,4x10,3x13", "2x1,3x20,4x8", 94, 1), ("U", "26,8,92,3,1,0", "5x4,4x8,3x14", "2x1,3x20,4x8", 94, 0), ("U", "26,8,92,3,1,0", "4x16,3x10", "2x1,3x20,4x8", 94, 1), ("U", "26,8,92,3,1,0", "4x16,3x10", "3x22,4x7", 94, 0), ("U", "26,8,92,3,1,0", "6x1,4x13,3x12", "2x1,3x20,4x8", 94, 0),
                          ("U", "26,8,92,3,1,0", "5x1,4x15,3x9,2x1", "2x1,3x20,4x8", 94, 0), ("U", "26,8,92,3,1,0", "4x16,3x10", "2x1,3x20,4x8", 94, 1), ("U", "26,8,92,3,0,0", "4x16,3x10", "2x1,3x20,4x8", 94, 0), ("U", "26,8,94,3,1,0", "4x16,3x10", "2x1,3x20,4x8", 94, 0), ("U", "26,7,94,3,0,0", "4x16,3x10", "3x22,4x7", 94, 1), ("U", "26,7,94,3,1,0", "4x16,3x10", "3x22,4x7", 94, 0),
                          ("U", "26,6,96,2,0,5", "5x2,4x14,3x10", "3x24,4x6", 96, 1), ("U", "26,6,96,2,0,6", "5x2,4x14,3x10", "3x24,4x6", 96, 0), ("U", "26,6,96,2,0,5", "4x18,3x8", "3x24,4x6", 96, 1), ("U", "26,6,96,3,0,5", "5x3,4x12,3x11", "3x24,4x6", 96, 1), ("U", "26,6,96,9,0,5", "5x6,4x6,3x14", "3x24,4x6", 96, 0), ("U", "26,6,96,2,0,5", "5x3,4x12,3x11", "3x24,4x6", 96, 0),
                          ("C", "4x16,3x10@7", "4x16,3x10", "3x22,4x7", 94, 1), ("C", "4x16,3x10@7", "4x16,3x10", "2x1,3x20,4x8", 94, 0), ("C", "4x16,3x10@7", "5x1,4x14,3x11", "3x22,4x7", 94, 0), ("C", "4x16,3x10@8", "4x16,3x10", "3x22,4x7", 94, 0)):
    ok = A.split_fits(k, c, P(R), P(C), e) == bool(want); bad += not ok; ok or print("FIT MISSED", k, c, R, C)
print("fit tests done", flush=True)
def edit(f):
    def g(p):
        s = open(p).read(); u = f(s); assert u != s; open(p, "w").write(u)
    return g
V = [l for l in open(E + CSV) if "s VERIFIED UNSAT" in l]; Y = next(l for l in V if '4x16,3x9@6' in l); Z = Y.rstrip("\n"); cs = next(csv.DictReader([open(E + CSV).readline(), Y])); csv_sub = lambda old, new: edit(lambda s: s.replace(Y, Y.replace(old, new)))
def far(f):
    def g(p): L = open(p).read().splitlines(); L[0] = json.dumps(f(json.loads(L[0]))); open(p, "w").write("\n".join(L) + "\n")
    return g
ALL = A.CHK
for name, f, ed in (("undamaged", None, None), ("case removed", CSV, edit(lambda s: s.replace(Y, ""))), ("verdict UNKNOWN", CSV, csv_sub("s VERIFIED UNSAT", "UNKNOWN")), ("SAT row added", CSV, edit(lambda s: s + Y.replace("s VERIFIED UNSAT", "SAT"))), ("second row with another CNF hash", CSV, edit(lambda s: s + Y.replace(cs["cnf_sha"], "a" * 64))),
                    ("proof hash of the empty file", CSV, csv_sub(cs["proof_sha"], A.EMPTY)), ("proof hash blank", CSV, csv_sub(cs["proof_sha"], "")), ("LP certificate removed", "pairfar_%s.jsonl" % t, edit(lambda s: s.split("\n", 1)[1])), ("LP certificate set to zero", "pairfar_%s.jsonl" % t, far(lambda z: z[:2] + [[]] + z[3:])),
                    ("LP certificate of another pair", "pairfar_%s.jsonl" % t, edit(lambda s: s.replace(s.split("\n")[0], s.split("\n")[1]))), ("pair with SAT types removed", "farkas_%s.jsonl" % t, edit(lambda s: s.split("\n", 1)[1])), ("root types removed", "ad_%s.csv" % t, edit(lambda s: s.split("\n")[0] + "\n")), ("input weakened by one", "assumes_26_30.csv", edit(lambda s: s.replace("26,29,93", "26,29,94")))):
    w = tempfile.mkdtemp(); d = w + "/research/campaign/g8-26-30-data"; shutil.copytree(D, d); os.makedirs(w + "/e/research/campaign/g8-e"); shutil.copytree(E + COL, w + "/e" + COL); shutil.copytree(os.path.dirname(os.path.dirname(D.rstrip("/"))) + "/results", w + "/research/results")
    A.defects.clear(); A.progress.clear(); A.CHK = ALL.replace("for a,b in audit.all_pairs(m,n,e)]", "for a,b in audit.all_pairs(m,n,e) if ms(a)!=%s]" % json.dumps([list(x) for x in OPEN]))
    if f: ed(w + "/e" + f if f.startswith("/") else d + "/" + f)
    x = A.assembled(d + "/", *K, d + "/assumes_26_30.csv", w + "/e", MORE); ok = len(x) == 1 and not A.defects if not f else not x; bad += not ok
    if not f: r = x[0]["regen"] if x else []; import hashlib, subprocess; j = [r[i] for i in range(0, len(r), max(1, len(r) // 12))]; o = w + "/x.cnf"; h = [subprocess.run([o if q == "@" else str(q) for q in a]).returncode == 0 and hashlib.sha256(open(o, "rb").read()).hexdigest() == s for s, a, _ in j]; bad += not all(h) or not h; name += " (hashes %d of %d)" % (sum(h), len(h))
    print("%-36s %s" % (name, "ok" if ok else "MISSED"), x[0]["routes"] if x else (A.progress or A.defects)[0][3][:110], flush=True); shutil.rmtree(w)
sys.exit(bad)
