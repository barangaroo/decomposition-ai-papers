"""Computational result 23: a check of Theorems 1 and 3 at larger sizes that does not use corner ideals.
For each n tested, cuts.c lists every envelope (hexagon with width sum p, or diagonal rectangle with
W+H=p and parity eps), removes every subset of k = capacity - n cells, and counts the remaining sets
that are connected, touch every support line of the envelope and have site perimeter p+3 (hex) or
p+2 (square). Each translation class is counted once (normalised envelope). By Lemma 7 / Lemma 10 every
minimizer arises this way, so the count must equal Theorem 1 / Theorem 3.
Sizes: the first two sizes of every step p (inflation roots and their successors), hexagonal p=10..30,
square p=8..22. With --long, instead the single hexagonal size n=103 (p=36), whose envelopes include deficit 5
(several minutes)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import os, subprocess, sys, time
from formulas import hex_count, square_count, hex_envelopes, square_rectangles

here = os.path.dirname(os.path.abspath(__file__))
exe = os.path.join(here, "cuts_%d.bin" % os.getpid())
subprocess.run(["cc", "-O2", "-o", exe, os.path.join(here, "cuts.c")], check=True)
t0 = time.time()
LONG = "--long" in sys.argv
cases = []
for p in ([] if LONG else range(10, 31)):
    n = 1 + ((p - 1) ** 2 + 3) // 12
    cases += [(1, n), (1, n + 1)]
for p in ([] if LONG else range(8, 23)):
    n = 1 + ((p - 1) ** 2 + 4) // 8
    cases += [(0, n), (0, n + 1)]
if LONG:
    cases = [(1, 103)]
maxdef = {0: 0, 1: 0}
for lat, n in cases:
    defs = [e[3] for e in hex_envelopes(n)] if lat else [r[3] for r in square_rectangles(n)]
    maxdef[lat] = max(maxdef[lat], max(defs))
    out = subprocess.run([exe, str(lat), str(n)], check=True, capture_output=True, text=True).stdout.split()
    assert len(out) == 1, out          # no INCOMPLETE flag
    want = hex_count(n) if lat else square_count(n)
    assert int(out[0]) == want, (lat, n, out, want)
os.remove(exe)
if LONG:
    print(f"[cuts-long] hexagonal n=103: brute-force cut count {want} equals Theorem 1; largest envelope deficit {maxdef[1]}")
else:
    print(f"[cuts] {len(cases)} sizes (hexagonal n<=72, square n<=57): brute-force cut counts equal Theorems 1 and 3; "
          f"largest envelope deficit {maxdef[1]} (hexagonal), {maxdef[0]} (square)")
print(f"cuts time {time.time() - t0:.1f} s")
