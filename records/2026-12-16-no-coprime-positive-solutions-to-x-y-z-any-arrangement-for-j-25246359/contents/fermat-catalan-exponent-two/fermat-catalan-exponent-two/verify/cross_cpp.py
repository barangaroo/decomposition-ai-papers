"""Cross-check the C++ enumerators (rebuilt from
finite/*.cpp) against the independent Python enumerator fc_enum.pairs.

Usage: python3 verify/cross_cpp.py H [bindir]
Asserts that the union of hits of p5_p5, p4_p5 and p3_pk (k>=7) at bound 2^H
equals pairs(2^H), and that each mode's hits lie in its own exponent class.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fc_enum import pairs, max_exp, INF
from math import isqrt

H = int(sys.argv[1])
BIN = sys.argv[2] if len(sys.argv) > 2 else "/tmp/vf"
exe = os.path.join(BIN, "fc_power_search")
hitre = re.compile(r"HIT: (\d+) \+ (\d+) = (\d+)")


def run(args):
    t = time.time()
    out = subprocess.run([exe] + args, capture_output=True, text=True, check=True).stdout
    hs = {tuple(sorted(map(int, m.groups()))) for m in hitre.finditer(out)}
    m = re.search(r"primitive_unique=(\d+)", out)
    assert m and int(m.group(1)) == len(hs), "HIT lines do not match primitive_unique count"
    return hs, time.time() - t


def e(v):
    return INF if v == 1 else max_exp(v)


def classes(t):
    """set of (j,k) max-exponent classes realised by triple t with a square term."""
    out = set()
    for i in range(3):
        S = t[i]
        if S == 1 or isqrt(S) ** 2 == S:
            o = [t[j] for j in range(3) if j != i]
            out.add(tuple(sorted((e(o[0]), e(o[1])))))
    return out


h55, t1 = run(["p5_p5", str(H)])
h45, t2 = run(["p4_p5", str(H)])
h3k, t3 = run(["p3_pk", str(H), "7"])
for t in h55:
    assert any(a >= 5 and b >= 5 for a, b in classes(t)), ("p5_p5 class", t)
for t in h45:
    assert any(x >= INF or x % 4 == 0 for c in classes(t) for x in c), ("p4_p5 class", t)
union = h55 | h45 | h3k
t0 = time.time()
mine = pairs(2 ** H)
tm = time.time() - t0
assert union == mine, f"MISMATCH at H={H}: cpp-only {sorted(union - mine)} python-only {sorted(mine - union)}"
print(f"cross_cpp H={H}: p5_p5 {len(h55)} hits ({t1:.1f}s), p4_p5 {len(h45)} ({t2:.1f}s), "
      f"p3_pk {len(h3k)} ({t3:.1f}s); union {len(union)} == independent Python pairs ({tm:.1f}s)")
