#!/usr/bin/env python3
"""The pairs g8-b could not refute directly, as plain CNFs (encode_loc.py --rows, no ball split) with a long limit.  hard_pairs.py SCRATCH [--jobs 3] [--timeout 7200]
Appends verified pairs to pairs/hard.csv; split it into pairs/hard_m_n_e.csv (same columns) before chain.py can use it.  Sent by g8-b, 23 Dec; the (25,25) pair 5x1,4x7,3x17 | 4x9,3x16 also settles its transpose."""
import argparse, csv, os, threading
from concurrent.futures import ThreadPoolExecutor
import pair_run as P
J = [(25, 25, 84, "5x1,4x7,3x17", "4x9,3x16"), (25, 25, 84, "4x9,3x16", "4x9,3x16"), (23, 27, 83, "4x2,3x25", "4x14,3x9"), (23, 28, 85, "4x1,3x27", "4x16,3x7"), (23, 27, 83, "4x2,3x25", "4x15,3x7,2x1"), (23, 28, 85, "4x1,3x27", "4x17,3x5,2x1"), (24, 27, 85, "4x4,3x23", "4x13,3x11")]
ap = argparse.ArgumentParser(); ap.add_argument("scratch"); ap.add_argument("--jobs", type=int, default=3); ap.add_argument("--timeout", type=int, default=7200); a = ap.parse_args(); os.makedirs(a.scratch, exist_ok=True)
F = P.H + "/pairs/hard.csv"; H = "m,n,e,type,cnf_sha,proof_sha,proof_bytes,verdict,seconds"; done = {(r["m"], r["n"], r["type"]) for r in P.A.rows(F)}; lock = threading.Lock()
def go(j):
    m, n, e, D, R = j
    if (str(m), str(n), D + "|" + R) in done: return
    r = P.certify(m, n, D, R, a.scratch, a.timeout); print(j, r[2:], flush=True)
    if len(r) == 5 and r[3] == P.A.OK:
        with lock:
            new = not os.path.exists(F); f = open(F, "a", newline="")
            if new: f.write(H + "\n")
            csv.writer(f, lineterminator="\n").writerow([m, n, e, D + "|" + R] + r); f.close()
with ThreadPoolExecutor(a.jobs) as ex: list(ex.map(go, J))
print("done")
