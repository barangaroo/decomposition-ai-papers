#!/usr/bin/env python3
"""Regenerate every CNF of the given levels (default: all) and compare the type list and sha256 with levels/*.tsv.gz.
Usage: check_hashes.py [m_n_k_R ...] [--sample STEP]"""
import sys, glob, gzip, hashlib, os
from multiprocessing import Pool
from encode_root import subcases, cnf_text
S_ = lambda t: ",".join(map(str, t)) or "-"
H = os.path.dirname(os.path.abspath(__file__))
def f(c): return hashlib.sha256(cnf_text(*c).encode()).hexdigest()
if __name__ == "__main__":
    av = sys.argv[1:]; step = 1
    if "--sample" in av:
        i = av.index("--sample"); step = int(av[i + 1]); del av[i:i + 2]
    bad = 0
    with Pool(4) as pool:
        for L in av or sorted(os.path.basename(p)[:-7] for p in glob.glob(H + "/levels/*.tsv.gz")):
            lv = tuple(map(int, L.split("_")))
            rows = [l.split("\t") for l in gzip.open(H + "/levels/%s.tsv.gz" % L, "rt").read().splitlines()]
            lst = [lv + c for c in subcases(*lv)]
            same = [(str(c[4]), S_(c[5]), S_(c[6])) for c in lst] == [tuple(r[:3]) for r in rows]
            ver = all(r[6] == "VERIFIED" for r in rows)
            h = pool.map(f, lst[::step], chunksize=8)
            ok = same and ver and h == [r[3] for r in rows[::step]]
            bad += not ok
            print(L, "types", len(rows), "list same", same, "all verified", ver, "hashed", len(h), "OK" if ok else "FAIL", flush=True)
    print("failures", bad)
