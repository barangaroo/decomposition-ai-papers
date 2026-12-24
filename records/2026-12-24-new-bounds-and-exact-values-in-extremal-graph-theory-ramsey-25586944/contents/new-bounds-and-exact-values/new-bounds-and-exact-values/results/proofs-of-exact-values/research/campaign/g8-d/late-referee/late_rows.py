#!/usr/bin/env python3
"""Re-solve rows that were finished after their thread's referee report.   late_rows.py G8E_DIR G8C_DIR OUT.csv [seed]
g8-e: (17,25) the 2 late cases + 25 random; (19,22) 80 random, the 10 slowest among those below 40 s included.  g8-c raw/: 25 random per level used (all levels with m >= 10, n = 22).
Each: rebuild the CNF with the thread's encoder, solve and check with the campaign binaries, compare CNF hash, proof hash, proof size, verdict."""
import csv, glob, gzip, hashlib, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
E, C, OUT = sys.argv[1:4]; rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 20261223); B = os.path.dirname(os.path.abspath(__file__)) + "/../../../f42-work/bin/"
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
RAW = """import sys; from encode_root import build
P=lambda s: tuple(map(int,s.split(','))) if s!='-' else ()
a=sys.argv; top,cl,_=build(*map(int,a[1].split('_')),int(a[2]),P(a[3]),P(a[4]))
open(a[5],'w').write('p cnf %d %d\\n'%(top,len(cl))+''.join(' '.join(map(str,c+[0]))+'\\n' for c in cl))"""
def go(j):
    kind, name, args, cs, ps, pb = j
    with tempfile.TemporaryDirectory() as d:
        c, p = d + "/c", d + "/p"
        if kind == "e": a = args.split(); subprocess.run([sys.executable, E + "/encode_pts.py", *a[:5], c, *a[5:]], check=True)
        else: subprocess.run([sys.executable, "-c", RAW, *args, c], cwd=C, check=True)
        subprocess.run([B + "cadical", "-q", "--unsat", "--lrat", "--binary=false", c, p], stdout=subprocess.DEVNULL)
        o = subprocess.run([B + "cake_lpr", "--CML_HEAP_SIZE=1200", "--CML_STACK_SIZE=300", c, p], capture_output=True, text=True).stdout.strip().splitlines()
        return [kind, name, args if kind == "e" else " ".join(args), sha(c) == cs, sha(p) == ps, os.path.getsize(p) == int(pb), o[-1] if o else ""]
J = []
for root, k in (("S17_25_16", 25), ("S19_22_21", 80)):
    R = list(csv.DictReader(open("%s/cases/%s.csv" % (E, root)))); S = {i for i, r in enumerate(R) if (r["D"], r["parts"]) in (("7", "1-1-1-1-1-1-1"), ("7", "2-1-1-1-1-1")) and root == "S17_25_16"}
    ok = [i for i, r in enumerate(R) if float(r["seconds"]) < 40]
    if root == "S19_22_21": S |= set(sorted(ok, key=lambda i: -float(R[i]["seconds"]))[:10])
    while len(S) < k: S.add(rnd.choice(ok))
    J += [("e", root, R[i]["args"], R[i]["cnf_sha"], R[i]["proof_sha"], R[i]["proof_bytes"]) for i in sorted(S)]
for f in sorted(glob.glob(C + "/raw/*_22_*_3.tsv.gz")):
    R = [l.split("\t") for l in gzip.open(f, "rt").read().splitlines() if l]
    J += [("c", os.path.basename(f)[:-7], [os.path.basename(f)[:-7], *r[:3]], r[3], r[4], r[5]) for r in rnd.sample(R, min(25, len(R)))]
with ThreadPoolExecutor(1) as ex, open(OUT, "w", newline="") as o:
    w = csv.writer(o, lineterminator="\n"); w.writerow("thread,root_or_level,args,cnf_sha_same,proof_sha_same,proof_bytes_same,verdict".split(",")); bad = n = 0
    for r in ex.map(go, J): w.writerow(r); o.flush(); n += 1; bad += not (r[3] and r[4] and r[5] and r[6] == "s VERIFIED UNSAT")
print("rows re-solved %d, not reproduced %d" % (n, bad))
