#!/usr/bin/env python3
"""Main verifier for the paper (run from verify/: python3 check.py).

Names as in the paper: E = Theorem 1, O = Theorem 2, E2 = Theorem 5, OH = Theorem 8, P1 = Lemma 11,
L2 = Lemma 12, U = Lemma 13, T = Lemma 14, R6 = Lemma 15, R = Lemma 16, S = Lemma 18, NA = Lemma 19,
Te = Lemma 20, To = Lemma 21, Q = Lemma 22.
What it checks (every success line is printed only after the asserts above it pass):
  1. check_thmE.c: every A in [1,22] (all 2^22 - 1 sets) against Lemma P1, Lemma L2 and Theorem E.
  2. brute_thmO.c: Theorem O for every odd N in [13, 61] and every even u = t - N in [6, (N-1)/2]
     (no set of size (N+1)/2 avoids t), and the controls u = 2, 4 (avoiding sets exist).
  3. mainenum.c: the main case of the proof of Theorem O (structure (S1)-(S3)) has no solution
     for every odd N in [13, 341] and every even u in [6, (N-1)/2].
  4. lemmaU_check.py: Lemma U for 3 <= h <= 18, with exactly the one stated exception.
  5. The arithmetic of Corollary 4: for 40 rational c in (2/3, 1) and every odd n from n0(c) to
     n0(c) + 4000, the pair (N, t) = (floor(cn), n) lies in the range of Theorem E or Theorem O.
  6. checkE2.c: Theorem E2 and Proposition 6 (N = 8) for every even N in [4, 28]: every set of size N/2+1
     (all of them, Gosper enumeration, no pruning) has every odd t in (N, 2N) as a subset sum,
     except exactly N = 4 (t = 7) and N = 6 (t = 11).
  7. testR.c: Lemma R for 6 <= M <= 34 and every odd t in [2M+1, 4M] (no counterexample), and its
     only failures with M in [3, 5]: (M, t) = (3, 7), (4, 11), (5, 11).
  8. The arithmetic of Corollary 7: for 40 rational c in (1/2, 1) and every odd n from n1(c) to
     n1(c) + 4000 with floor(cn) even, (N, t) = (floor(cn), n) has N even, N >= 8 and N < t < 2N.
  9. checkOH.c: Theorem OH for every odd N in [15, 45] and every odd t in [(3N+1)/2, 2N-1] (no set of size
     (N+1)/2 avoids t), also at N = 13 (below the threshold of the theorem), the range of Theorem O again,
     and the controls t = N+2, N+4 (avoiding sets exist); the total search-tree size is asserted.
 10. lemmasOH_check.py: Lemmas S, NA (and Step 4 of its proof), Te, To and Q in finite ranges, with the
     failures of NA at N = 11 and of Te at M = 8.
 11. The arithmetic of Corollary 10: for 40 rational c in (1/2, 1) and the 2001 odd n from the least
     admissible n upward, (floor(cn), n) lies in the range of Theorem E2 or of Corollary 9.
It does not check the proofs on paper; the Lean files check P1, L2, U, E, O, T, R6, R, E2 and the lemmas,
theorem and corollaries of Section 7 separately.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import ceil, floor

HERE = os.path.dirname(os.path.abspath(__file__))
TMP = tempfile.mkdtemp(prefix="e361-")
NODES_OH = 11957903720   # see step 9


def build(name):
    exe = os.path.join(TMP, name)
    subprocess.run(["cc", "-O2", "-o", exe, os.path.join(HERE, name + ".c")], check=True)
    return exe


def run(args):
    r = subprocess.run(args, capture_output=True, text=True)
    return r.returncode, r.stdout


# ---- 1. Lemmas P1, L2 and Theorem E, all subsets of [1,22] ----
code, out = run([build("check_thmE")])
assert code == 0, out[-500:]
assert out.strip().splitlines()[-1] == "NMAX=22 checked: E=4999391 P1=20460930 L2=2828110 failures=0", out[-300:]
print("1. P1, L2, E: all 4194303 nonempty subsets of [1,22]; instances E=4999391 P1=20460930 L2=2828110; 0 failures")

# ---- 2. Theorem O by plain search, odd N in [13,61] ----
code, out = run([build("brute_thmO"), "13", "61"])
assert code == 0, out[-500:]
rows = re.findall(r"^N=(\d+) t=(\d+) u=(\d+) avoiding_sets=(\d+)", out, re.M)
nO = nctl = 0
for N, t, u, k in rows:
    N, t, u, k = int(N), int(t), int(u), int(k)
    assert t == N + u and N % 2 == 1 and u % 2 == 0 and 2 <= u <= (N - 1) // 2
    if u >= 6:
        assert k == 0, (N, t)
        nO += 1
    else:
        assert k > 0, (N, t)
        nctl += 1
assert {int(r[0]) for r in rows} == set(range(13, 62, 2))
assert out.strip().splitlines()[-1] == "failures=0"
assert nO == 169 and nctl == 50, (nO, nctl)
print(f"2. Theorem O: odd N in [13,61], {nO} pairs (N,t) with 6 <= t-N <= (N-1)/2, no set of size (N+1)/2 avoids t; "
      f"{nctl} control pairs with t-N in {{2,4}} have avoiding sets")

# ---- 3. main case of the proof of Theorem O, odd N in [13,341] ----
exe = build("mainenum")
nM = 0
for N in range(13, 342, 2):
    for u in range(6, (N - 1) // 2 + 1, 2):
        code, out = run([exe, str(N), str(u)])
        m = re.search(r"^N=(\d+) u=(\d+) t=(\d+) sols=(\d+) nodes=(\d+)", out, re.M)
        assert code == 0 and m and int(m.group(1)) == N and int(m.group(2)) == u, out
        assert int(m.group(4)) == 0, (N, u)
        nM += 1
assert nM == 6889, nM
print(f"3. main case of Theorem O: odd N in [13,341], {nM} pairs (N,u), no solution")

# ---- 4. Lemma U, 3 <= h <= 18 ----
code, out = run([sys.executable, os.path.join(HERE, "lemmaU_check.py"), "18"])
assert code == 0, out[-500:]
assert out.strip().splitlines()[-1] == "failures = 0"
nL = sum(int(x) for x in re.findall(r"valid_L=(\d+)", out))
assert len(re.findall(r"^h=\d+ valid_L=", out, re.M)) == 16 and nL == 1814, nL
print(f"4. Lemma U: 3 <= h <= 18, {nL} admissible sets L, one exception (h=4, L={{2,4,5,7}})")


# ---- 5. Corollary 4: (floor(cn), n) lies in the range of Theorem E or O ----
def n0(c):
    """Least odd n with n > 4/(1-c) and n >= 2/(3c-2)."""
    a = floor(Fraction(4) / (1 - c)) + 1
    b = ceil(Fraction(2) / (3 * c - 2))
    n = max(a, b)
    return n if n % 2 else n + 1


def in_E(N, t):
    return N % 2 == 0 and t % 2 == 1 and N < t and 2 * t <= 3 * N


def in_O(N, t):
    return N % 2 == 1 and t % 2 == 1 and N + 6 <= t and 2 * t + 1 <= 3 * N


cs = sorted({Fraction(p, q) for q in range(4, 60) for p in range(q) if Fraction(2, 3) < Fraction(p, q) < 1})
cs = [cs[i * (len(cs) - 1) // 39] for i in range(40)]
nC = 0
for c in cs:
    for n in range(n0(c), n0(c) + 4001, 2):
        N = floor(c * n)
        assert in_E(N, n) or in_O(N, n), (c, n, N)
        nC += 1
assert nC == 40 * 2001
print(f"5. Corollary 4: {len(cs)} values of c in (2/3,1), {nC} odd n from n0(c): every (floor(cn), n) is in the range of Theorem E or O")

# ---- 6. Theorem E2 and N = 8: every set of size N/2+1, even N in [4,28] ----
code, out = run([build("checkE2"), "4", "28"])
assert code == 0, out[-500:]
rows = re.findall(r"^N=(\d+) sets=(\d+):(.*)$", out, re.M)
assert [int(r[0]) for r in rows] == list(range(4, 29, 2)), rows
nS = 0
for N, sets, rest in rows:
    N, sets = int(N), int(sets)
    k, num = N // 2 + 1, 1
    for i in range(k):                      # sets must equal binomial(N, N/2+1)
        num = num * (N - i) // (i + 1)
    assert sets == num, (N, sets, num)
    nS += sets
    if N == 4:
        assert rest.strip() == "t=7:1", rest
    elif N == 6:
        assert rest.strip() == "t=11:2", rest
    else:
        assert rest.strip() == "none avoid any odd t in (N,2N-1]", rest
print(f"6. Theorem E2 and N = 8: even N in [4,28], all {nS} sets of size N/2+1; avoiding sets only at N = 4 (t = 7) and N = 6 (t = 11)")

# ---- 7. Lemma R, 6 <= M <= 34, and its failures for M in [3,5] ----
exe = build("testR")
r = subprocess.run([exe, "3", "34"], capture_output=True, text=True)
assert r.returncode == 0 and r.stderr.count(" done") == 32, r.stderr[-300:]
fails = {(int(a), int(b)) for a, b in re.findall(r"^M=(\d+) t=(\d+) k=\d+: \d+ counterexamples", r.stdout, re.M)}
assert fails == {(3, 7), (4, 11), (5, 11)}, fails
inst = {int(a): (int(b), int(c)) for a, b, c in re.findall(r"^M=(\d+) instances=(\d+) nodes=(\d+)$", r.stdout, re.M)}
assert sorted(inst) == list(range(3, 35)), sorted(inst)
# Search-tree sizes of testR.c for M = 6..34, recorded from a run on 2026-12-20; the search is deterministic, so a
# checker that prunes or skips part of its range (and still reports no counterexample) changes these numbers.
NODES = {6: 29, 7: 60, 8: 83, 9: 158, 10: 198, 11: 369, 12: 464, 13: 809, 14: 1011, 15: 1717, 16: 2140, 17: 3580,
         18: 4326, 19: 7032, 20: 8740, 21: 13764, 22: 16818, 23: 26414, 24: 32418, 25: 49451, 26: 61064, 27: 92000,
         28: 113375, 29: 169720, 30: 208031, 31: 306104, 32: 380298, 33: 552759, 34: 680684}
for M in range(6, 35):          # every pair (M, t) with ceil((t+5)/4) <= M is searched: count them independently
    want = sum(1 for t in range(2 * M + 1, 4 * M + 1, 2) if -(-(t + 5) // 4) <= M)
    assert inst[M][0] == want and want > 0 and inst[M][1] == NODES[M], (M, inst[M], want)
nRp = sum(inst[M][0] for M in range(6, 35))
print(f"7. Lemma R: 6 <= M <= 34, every odd t in [2M+1, 4M]: no counterexample ({nRp} pairs (M,t) searched); "
      "for M in [3,5] it fails exactly at (M,t) = (3,7), (4,11), (5,11)")


# ---- 8. Corollary 7: (floor(cn), n) lies in the range of Theorem E2 or of Proposition 6 ----
def n1(c):
    """Least odd n with n >= 1/(2c-1) and n >= 8/c."""
    n = max(ceil(1 / (2 * c - 1)), ceil(Fraction(8) / c))
    return n if n % 2 else n + 1


cs2 = sorted({Fraction(p, q) for q in range(3, 60) for p in range(q) if Fraction(1, 2) < Fraction(p, q) < 1})
cs2 = [cs2[i * (len(cs2) - 1) // 39] for i in range(40)]
nC2 = nEv = 0
for c in cs2:
    for n in range(n1(c), n1(c) + 4001, 2):
        N = floor(c * n)
        nC2 += 1
        if N % 2 == 0:
            assert N >= 8 and N < n < 2 * N, (c, n, N)
            nEv += 1
assert nC2 == 40 * 2001 and nEv > 0
print(f"8. Corollary 7: {len(cs2)} values of c in (1/2,1), {nC2} odd n from n1(c), {nEv} with floor(cn) even: "
      "each has N = floor(cn) >= 8 even and N < n < 2N")

# ---- 9. Theorem OH: every set of size (N+1)/2, odd N in [13,45], odd t in [N+2, 2N-1] ----
code, out = run([build("checkOH"), "13", "45"])
assert code == 0 and out.strip().splitlines()[-1] == "done 13..45", out[-300:]
rows = re.findall(r"^N=(\d+) t=(\d+) k=(\d+) avoiding=(\d+)(\+?) nodes=(\d+)$", out, re.M)
assert len(rows) == sum((N - 1) // 2 for N in range(13, 46, 2)), len(rows)
nOH = nOH13 = nOO = nctl = nodes = 0
for N, t, k, a, plus, nd in rows:
    N, t, k, a, nd = int(N), int(t), int(k), int(a), int(nd)
    assert N % 2 == 1 and t % 2 == 1 and N + 2 <= t <= 2 * N - 1 and k == (N + 1) // 2
    nodes += nd
    if 2 * t >= 3 * N + 1:
        assert a == 0 and not plus, (N, t)
        if N >= 15:
            nOH += 1
        else:
            nOH13 += 1
    elif t >= N + 6:
        assert a == 0 and not plus, (N, t)
        nOO += 1
    else:
        assert a > 0, (N, t)
        nctl += 1
assert {int(r[0]) for r in rows} == set(range(13, 46, 2))
assert (nOH, nOH13, nOO, nctl) == (120, 3, 81, 34), (nOH, nOH13, nOO, nctl)
# Total number of search nodes, recorded from a run on 2026-12-23; the search is deterministic, so a checker
# that prunes or skips part of its range changes this number.
assert nodes == NODES_OH, nodes
print(f"9. Theorem OH: odd N in [15,45], {nOH} pairs (N,t) with (3N+1)/2 <= t <= 2N-1, no set of size (N+1)/2 avoids t; "
      f"also N = 13 ({nOH13} pairs) and the range of Theorem O ({nOO} pairs); {nctl} control pairs t = N+2, N+4 have "
      f"avoiding sets; {nodes} search nodes")

# ---- 10. Lemmas S, NA, Te, To, Q ----
code, out = run([sys.executable, os.path.join(HERE, "lemmasOH_check.py")])
assert code == 0 and out.strip().splitlines()[-1] == "failures = 0", out[-500:]
for key in ("S: 3 <= h <= 14, 12 admissible", "NA: odd N in [13,25], 49 pairs", "at N = 11 it fails for t = 17, 19, 21", "where the only 6-element avoiding sets in [1,11] are",
            "Step 4 of NA: odd N in [13,33], 3178 configurations", "Te: even M in [10,28] (10 values)",
            "it fails at M = 8", "To: odd M in [13,25] (7 values)", "Q: odd N in [11,27] (9 values)"):
    assert key in out, key
print("10. Lemmas S (3 <= h <= 14), NA (odd N in [13,25]; fails at N = 11), Step 4 of NA (3178 configurations), "
      "Te (even M in [10,28]; fails at M = 8), To (odd M in [13,25]), Q (odd N in [11,27]): no failure")


# ---- 11. Corollary 10: (floor(cn), n) lies in the range of Theorem E2 or of Corollary 9 ----
def admissible(c, n):
    return n % 2 == 1 and (2 * c - 1) * n >= 1 and (1 - c) * n > 4 and c * n >= 16


nC3 = 0
for c in cs2:
    n = 1
    while not admissible(c, n):
        n += 1
    for n in range(n, n + 4001, 2):
        assert admissible(c, n)
        N = floor(c * n)
        if N % 2 == 0:
            assert N >= 10 and N < n < 2 * N, (c, n, N)
        else:
            assert N >= 15 and N + 6 <= n <= 2 * N - 1, (c, n, N)
        nC3 += 1
assert nC3 == 40 * 2001
print(f"11. Corollary 10: {len(cs2)} values of c in (1/2,1), {nC3} admissible odd n: every (floor(cn), n) is in the "
      "range of Theorem E2 or Corollary 9")
print("all checks passed: E, O, E2, OH, their lemmas, Cor. 4, 7, 10")
