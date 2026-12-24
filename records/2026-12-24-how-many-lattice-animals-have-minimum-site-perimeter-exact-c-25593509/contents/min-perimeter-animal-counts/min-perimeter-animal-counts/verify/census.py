"""Computational result 22: exhaustive census of all fixed animals, compared with Theorems 1 and 3.
Compiles census.c with the system C compiler, enumerates every fixed polyhex with n <= 14 cells and
every fixed polyomino with n <= 16 cells, and records for each n the full histogram of
(site perimeter, number of adjacent pairs). It asserts:
  * totals equal the known numbers of fixed animals (OEIS A001207, A001168);
  * minimum site perimeter = ceil(sqrt(12n-3))+3 (hex) and ceil(sqrt(8n-4))+2 (square, n>=2);
  * the number of animals attaining it equals Theorem 1 / Theorem 3;
  * hex: the maximum number of adjacent pairs is 3n-p and the site-perimeter minimizers are exactly
    the adjacency maximizers (Proposition 2)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import os, subprocess, sys, time
from collections import defaultdict
from formulas import hex_count, square_count, hex_p, square_p, hex_envelopes, square_rectangles

HEXN, SQN = (int(a) for a in sys.argv[1:3]) if len(sys.argv) > 2 else (14, 16)
A001207 = [1, 3, 11, 44, 186, 814, 3652, 16689, 77359, 362671, 1716033, 8182213, 39267086,
           189492795, 918837374, 4474080844]
A001168 = [1, 2, 6, 19, 63, 216, 760, 2725, 9910, 36446, 135268, 505861, 1903890, 7204874,
           27394666, 104592937, 400795844, 1540820542]

here = os.path.dirname(os.path.abspath(__file__))
exe = os.path.join(here, "census_%d.bin" % os.getpid())
subprocess.run(["cc", "-O2", "-o", exe, os.path.join(here, "census.c")], check=True)


def run(hexflag, N):
    out = subprocess.run([exe, str(hexflag), str(N)], check=True, capture_output=True, text=True).stdout
    h, tot = defaultdict(dict), {}
    for line in out.split("\n"):
        t = line.split()
        if t and t[0] == "H":
            h[int(t[1])][(int(t[2]), int(t[3]))] = int(t[4])
        elif t and t[0] == "T":
            tot[int(t[1])] = int(t[2])
    return h, tot


t0 = time.time()
summary = []
for hexflag, N, ref in ((1, HEXN, A001207), (0, SQN, A001168)):
    h, tot = run(hexflag, N)
    assert sorted(tot) == list(range(1, N + 1))
    for n in range(1, N + 1):
        assert tot[n] == ref[n - 1], (hexflag, n, tot[n])
        d = h[n]
        smin = min(a for a, b in d)
        nsite = sum(c for (a, b), c in d.items() if a == smin)
        if hexflag:
            p = hex_p(n)
            assert smin == p + 3, (n, smin)
            assert nsite == hex_count(n), (n, nsite)
            bmax = max(b for a, b in d)
            assert bmax == 3 * n - p, (n, bmax)
            nbond = sum(c for (a, b), c in d.items() if b == bmax)
            both = sum(c for (a, b), c in d.items() if a == smin and b == bmax)
            assert nbond == nsite == both, (n, nbond, nsite, both)
        else:
            assert smin == (4 if n == 1 else square_p(n) + 2), (n, smin)
            assert nsite == square_count(n), (n, nsite)
    summary.append((N, sum(tot.values())))
os.remove(exe)
dh = max(e[3] for n in range(1, HEXN + 1) for e in hex_envelopes(n))
dq = max(r[3] for n in range(2, SQN + 1) for r in square_rectangles(n))
print(f"[census] hexagonal n<=%d (%d animals) and square n<=%d (%d animals): minima, minimizer counts "
      f"and the hexagonal site/adjacency coincidence agree with Theorems 1, 3 and Proposition 2"
      % (summary[0][0], summary[0][1], summary[1][0], summary[1][1]))
print(f"[census] largest envelope deficit exercised: {dh} (hexagonal), {dq} (square)")
print(f"census time {time.time() - t0:.1f} s")
