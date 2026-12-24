#!/usr/bin/env python3
"""Stress file (run from verify/: python3 stress.py). It tries to break the results of the paper.

  A. Independent recomputation. A descending depth-first search written in Python (a different
     program and search order from the C checkers) decides, for every N in [3,30] and every odd t
     with N < t < 2N, whether some A in [1,N] with floor(N/2)+1 elements avoids t. It asserts that
     no such set exists whenever (N,t) is in the range of Theorem E, O, E2 or OH (Theorem 8), or N = 8
     (Proposition 6), or N = 13 with (3N+1)/2 <= t <= 2N-1, and that the classification drawn in Figure 1
     (paper/figures/fig1_data.txt) is exactly this recomputation. It also tests Lemmas T, R6, R, Te, To
     and Q by a search over sets with a prescribed maximum.
  B. Boundary and excluded cases: the sets A_2, A_4 of the sharpness statement avoid t = N+2, N+4
     for every odd N in [5,301]; Theorem E fails at t = 3N/2 + 1 for N = 4; the reduction step needs
     N >= 7 (N = 5, t = 7, A = {1,2,3}); the P1 example (N = 59, t = 63); the Lemma U exception;
     the failures of E2 at N = 4, 6, of Theorem OH at N = 11 and of Lemmas T, R6, R, Te below their
     thresholds.
  C. Mutations: deliberately wrong versions of the statements and of the checkers must fail.
  D. The python -O refusal (the guard below).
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


def sums(A):
    S = 1
    for a in A:
        S |= S << a
    return S


def avoids(A, t):
    return not (sums(A) >> t) & 1


def avoid_exists(N, t, k):
    """Is there A in [1,N] with |A| = k and t not a subset sum? Descending DFS, bitset of sums <= t."""
    mask = (1 << (t + 1)) - 1
    tb = 1 << t

    def go(x, need, S):
        if need == 0:
            return True
        if x < need:
            return False
        if x != t:
            S2 = (S | (S << x)) & mask
            if not S2 & tb and go(x - 1, need - 1, S2):
                return True
        return go(x - 1, need, S)

    return go(N, k, 1)


def in_E(N, t):
    return N % 2 == 0 and t % 2 == 1 and N < t and 2 * t <= 3 * N


def in_O(N, t):
    return N % 2 == 1 and t % 2 == 1 and N + 6 <= t and 2 * t + 1 <= 3 * N


def in_E2(N, t):
    return N % 2 == 0 and N >= 10 and t % 2 == 1 and N < t < 2 * N


def in_OH(N, t):
    return N % 2 == 1 and N >= 15 and t % 2 == 1 and 3 * N + 1 <= 2 * t and t <= 2 * N - 1


def avoid_with_max(M, t, k):
    """Is there A in [1,M] with M in A, |A| = k and t not a subset sum? (descending DFS)"""
    if t == M:
        return False
    mask = (1 << (t + 1)) - 1
    tb = 1 << t

    def go(x, need, S):
        if need == 0:
            return True
        if x < need:
            return False
        if x != t:
            S2 = (S | (S << x)) & mask
            if not S2 & tb and go(x - 1, need - 1, S2):
                return True
        return go(x - 1, need, S)

    return go(M - 1, k - 1, (1 | (1 << M)) & mask)


# ---------------- A. independent recomputation ----------------
grid = {}
for N in range(3, 31):
    for t in range(N + 1, 2 * N):
        if t % 2:
            assert avoid_exists(N, t, N // 2)            # the evens (or any floor(N/2) of them) attain floor(N/2)
            grid[(N, t)] = avoid_exists(N, t, N // 2 + 1)  # True: F(N,t) > floor(N/2)
proved = [k for k in grid if in_E(*k) or in_O(*k) or in_E2(*k) or in_OH(*k)]
assert proved and not any(grid[k] for k in proved)
above = sorted(k for k in grid if grid[k])
assert all(not (in_E(*k) or in_O(*k) or in_E2(*k) or in_OH(*k)) for k in above)
assert not any(grid[(8, t)] for t in range(9, 16, 2))          # Proposition 6: N = 8
assert not any(grid[(13, t)] for t in (21, 23, 25))             # Theorem OH holds at N = 13 (by computation)
assert [t for t in range(17, 22, 2) if grid[(11, t)]] == [17, 19, 21]   # and fails at N = 11
assert [k for k in above if k[0] % 2 == 0] == [(4, 7), (6, 11)], [k for k in above if k[0] % 2 == 0]
nE = sum(1 for k in proved if in_E(*k))
nO = sum(1 for k in proved if in_O(*k))
nE2 = sum(1 for k in proved if in_E2(*k))
nE2new = sum(1 for k in proved if in_E2(*k) and not in_E(*k))
nOH = sum(1 for k in proved if in_OH(*k))
print(f"A. recomputation: {len(grid)} pairs (N,t), N in [3,30], odd t in (N,2N); "
      f"{nE} in the range of Theorem E, {nO} in the range of Theorem O, {nE2} in the range of Theorem E2 "
      f"({nE2new} of them outside Theorem E) and {nOH} in the range of Theorem OH, all with F = floor(N/2); "
      f"F(8,t) = 4 for odd t in (8,16); F(13,t) = 6 for t = 21, 23, 25; F(11,t) > 5 for t = 17, 19, 21; "
      f"{len(above)} pairs outside these ranges have F > floor(N/2), and the only even N among them are N = 4 (t = 7), N = 6 (t = 11)")
fig = os.path.join(HERE, "..", "paper", "figures", "fig1_data.txt")
drawn = {}
for line in open(fig, encoding="utf-8"):
    if line.strip() and not line.startswith("#"):
        N, t, s = line.split()
        drawn[(int(N), int(t))] = s
expect = {k: ("proved" if k in proved else "above" if grid[k] else "equal") for k in grid}
assert drawn == expect, sorted(set(drawn.items()) ^ set(expect.items()))[:5]
print(f"A. Figure 1 data agree with the recomputation on all {len(drawn)} points")

# ---------------- B. boundary and excluded cases ----------------
nb = 0
for N in range(5, 302, 2):
    for u, low in ((2, [1]), (4, [1, 2])):
        t = N + u
        A = sorted(set(low + [(t - 1) // 2] + list(range((t + 3) // 2, N + 1))))
        assert len(A) == (N + 1) // 2 and max(A) <= N and min(A) >= 1, (N, u, A)
        assert avoids(A, t), (N, u)
        nb += 1
print(f"B. sharpness: A_2 and A_4 have (N+1)/2 elements and avoid t = N+2, N+4 for all odd N in [5,301] ({nb} sets)")
assert avoids([1, 2, 3], 7)                    # N = 4, t = 7 = 3N/2 + 1: F(4,7) = 3 > 2
assert not avoid_exists(4, 5, 3)               # inside the range of Theorem E
for N in (8, 12, 16, 20):                      # t = 3N/2 + 1: outside Theorem E; N = 8 is Proposition 6, the others are in Theorem E2
    assert not avoid_exists(N, 3 * N // 2 + 1, N // 2 + 1)
    assert N == 8 or in_E2(N, 3 * N // 2 + 1)
print("B. t = 3N/2 + 1: F(4,7) = 3 (exception); F(N,3N/2+1) = N/2 for N = 8, 12, 16, 20 (N = 8: Proposition 6; N >= 12: Theorem E2)")
assert avoids([1, 2, 3], 7) and 5 not in [1, 2, 3]   # N = 5: |A| = 3 = (N+1)/2, max A < N: why the reduction needs N >= 7
for N in range(7, 22, 2):
    for t in range(N + 2, (3 * N - 1) // 2 + 1, 2):
        # every avoiding A of size (N+1)/2 contains N (the reduction of Step 1), checked by search over A without N
        assert not avoid_exists(N - 1, t, (N + 1) // 2), (N, t)
print("B. reduction step: fails at N = 5 (A = {1,2,3}, t = 7); holds for odd N in [7,21]")
P1ex = [1, 2, 31] + list(range(33, 60))
assert len(P1ex) == 30 and avoids(P1ex, 63)
L = [2, 4, 5, 7]
SL = sums(L)
assert not (SL >> 8) & 1 and not (SL >> 10) & 1 and (SL >> 9) & 1 and min(L) == 2
tmpc = tempfile.mkdtemp(prefix="e361c-")
subprocess.run(["cc", "-O2", "-o", os.path.join(tmpc, "mainenum"), os.path.join(HERE, "mainenum.c")], check=True)
for Nc, uc in ((13, 2), (13, 4), (101, 2), (101, 4)):
    r = subprocess.run([os.path.join(tmpc, "mainenum"), str(Nc), str(uc)], capture_output=True, text=True)
    assert r.returncode == 0 and int(r.stdout.split("sols=")[1].split()[0]) > 0, (Nc, uc, r.stdout)
print("B. positive control: mainenum.c finds structured avoiding sets at u = 2, 4 (N = 13, 101)")
NU = [1, 2, 3, 11, 13, 14, 15, 16]
assert len(NU) == 8 and avoids(NU, 23) and any(x % 2 for x in NU)   # an extremal set for N = 16, t = 23 other than the evens
print("B. P1 example (N = 59, t = 63, 30 elements) avoids t; Lemma U exception L = {2,4,5,7} misses 8 and 10; "
      "{1,2,3,11,13,14,15,16} is a second extremal set for N = 16, t = 23")
# Lemmas T, R6, R by search over sets with maximum M (a different program from testR.c and from the AI referee's checker)
nT = nR = nR6 = 0
for M in range(7, 18, 2):                                   # Lemma T: odd M >= 7, |A| = (M+3)/2
    assert not avoid_with_max(M, 2 * M + 1, (M + 3) // 2), M
    nT += 1
assert avoids([1, 3, 4, 5], 11) and 2 * 4 >= 5 + 3        # Lemma T fails at M = 5
for M in range(1, 17):
    for t in range(2 * M + 1, 4 * M + 1, 2):
        k6, k5 = -(-(t + 6) // 4), -(-(t + 5) // 4)
        if k6 <= M:                                         # Lemma R6: any M, |A| >= (t+6)/4
            assert not avoid_with_max(M, t, k6), ("R6", M, t)
            nR6 += 1
        if k5 <= M and M >= 6:                              # Lemma R: M >= 6, |A| >= (t+5)/4
            assert not avoid_with_max(M, t, k5), ("R", M, t)
            nR += 1
Rfail = sorted((M, t) for M in range(1, 6) for t in range(2 * M + 1, 4 * M + 1, 2)
               if -(-(t + 5) // 4) <= M and avoid_with_max(M, t, -(-(t + 5) // 4)))
assert Rfail == [(3, 7), (4, 11), (5, 11)], Rfail
assert avoids([1, 2, 3], 7) and avoids([1, 2, 3, 4], 11) and avoids([1, 3, 4, 5], 11)
# Lemmas Te, To, Q of Section 7 by the same search (a different program from lemmasOH_check.py)
for M in range(10, 21, 2):                                  # Lemma Te: even M >= 10, |A| = M/2 + 1, target 2M + 1
    assert not avoid_with_max(M, 2 * M + 1, M // 2 + 1), ("Te", M)
assert avoid_with_max(8, 17, 5)                             # Lemma Te fails at M = 8
for M in range(13, 22, 2):                                  # Lemma To: odd M >= 13, |A| = (M+3)/2, target 2M + 3
    assert not avoid_with_max(M, 2 * M + 3, (M + 3) // 2), ("To", M)
for N in range(15, 24, 2):                                  # Lemma Q: A in [1,N-1], |A| = (N+1)/2, target 2N - 1
    assert not avoid_exists(N - 1, 2 * N - 1, (N + 1) // 2), ("Q", N)
print("B. Lemma Te for even M in [10,20] (fails at M = 8), Lemma To for odd M in [13,21], Lemma Q for odd N in [15,23]: no avoiding set")
print(f"B. Lemma T for odd M in [7,17] ({nT} cases), Lemma R6 for M <= 16 ({nR6} pairs (M,t)), Lemma R for 6 <= M <= 16 "
      f"({nR} pairs): no avoiding set; Lemma T fails at M = 5 ({{1,3,4,5}}, t = 11); Lemma R fails for M <= 5 exactly at "
      f"(M,t) = (3,7), (4,11), (5,11)")

# ---------------- C. mutations ----------------
mut = 0
# C1. Theorem E with size N/2 instead of N/2 + 1: the evens avoid every odd t.
assert all(avoids(range(2, N + 1, 2), t) for N in range(2, 31, 2) for t in range(N + 1, 3 * N // 2 + 1, 2))
mut += 1
# C2. Theorem O with t - N = 4 allowed: rejected by A_4 (checked in B for every odd N).
assert any(grid[(N, N + 4)] for N in range(13, 31, 2))
mut += 1
# C3. Theorem E extended to t = 3N/2 + 1: rejected at N = 4.
assert avoid_exists(4, 7, 3)
mut += 1
# C4. Lemma L2 without its second size condition: rejected by M = 6, t = 17, A = {1,3,4,5,6}.
assert avoids([1, 3, 4, 5, 6], 17) and 2 * 5 >= 6 + 4 and not 2 * 5 > 17 - 6 + 1
mut += 1
# C5. Lemma P1 with |A| >= (N+1)/2 for odd N: rejected by N = 3, t = 5, A = {1,3}.
assert avoids([1, 3], 5)
mut += 1
# C6. Corollary 4 with the threshold n >= 2/(3c-2) dropped: some odd n > 4/(1-c) leaves both ranges.
c = Fraction(7, 10)
bad = [n for n in range(floor(4 / (1 - c)) + 1, ceil(2 / (3 * c - 2)), 2)
       if not (in_E(floor(c * n), n) or in_O(floor(c * n), n))]
assert bad, "threshold mutation not detected"
mut += 1
# C7. Corollary 4 with n > 4/(1-c) weakened to n > 2/(1-c): some odd n has floor(cn) odd and n - floor(cn) in {2, 4}.
c = Fraction(9, 10)
bad = [n for n in range(max(floor(2 / (1 - c)) + 1, ceil(2 / (3 * c - 2))), floor(4 / (1 - c)) + 1)
       if n % 2 and not (in_E(floor(c * n), n) or in_O(floor(c * n), n))]
assert bad, "threshold mutation not detected"
mut += 1
# C8-C11. Corrupted checkers must report failures.
tmp = tempfile.mkdtemp(prefix="e361m-")


def corrupted(src, edits, args, marker):
    """Apply text edits to a checker, run it, and return True if it reports a failure."""
    text = open(os.path.join(HERE, src), encoding="utf-8").read()
    for old, new in edits:
        assert text.count(old) == 1, (src, old)
        text = text.replace(old, new)
    path = os.path.join(tmp, src)
    open(path, "w", encoding="utf-8").write(text)
    if src.endswith(".c"):
        subprocess.run(["cc", "-O2", "-o", path[:-2], path], check=True)
        cmd = [path[:-2]] + args
    else:
        cmd = [sys.executable, path] + args
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode != 0 and marker in r.stdout


small = ("#define NMAX 22", "#define NMAX 12")
# C8: check_thmE with the size in Theorem E lowered to N/2.
assert corrupted("check_thmE.c", [small, ("if(N%2||k!=N/2+1) continue;", "if(N%2||k!=N/2) continue;")], [], "E FAIL")
mut += 1
# C9: check_thmE with a subset-sum table that ignores the largest element of A.
assert corrupted("check_thmE.c", [small, ("for(int i=0;i<k;i++){ for(int s=cur;", "for(int i=0;i<k-1;i++){ for(int s=cur;")], [], "FAIL")
mut += 1
# C10: brute_thmO with the range of Theorem O widened to t - N = 4.
assert corrupted("brute_thmO.c", [("(u>=6&&found)?", "(u>=4&&found)?"), ("if(u>=6&&found) bad++;", "if(u>=4&&found) bad++;")],
                 ["13", "21"], "COUNTEREXAMPLE")
mut += 1
# C11: lemmaU_check with the stated exception removed.
assert corrupted("lemmaU_check.py", [("exc = (h == 4 and L == [2, 4, 5, 7])", "exc = False")], ["6"], "LEMMA U FAILS 4 [2, 4, 5, 7]")
mut += 1
# C12. Theorem E2 with N = 6 allowed: rejected by F(6,11) = 4.
assert grid[(6, 11)] and avoid_exists(6, 11, 4)
mut += 1
# C13. Lemma R without M >= 6: rejected by M = 5, A = {1,3,4,5}, t = 11 (t + 5 <= 4|A|, 2M + 1 <= t).
assert avoids([1, 3, 4, 5], 11) and 11 + 5 <= 4 * 4 and 2 * 5 + 1 <= 11
mut += 1
# C14. Lemma T with M >= 5: rejected by the same set (|A| = 4 >= (5+3)/2, 2M + 1 = 11).
assert avoid_with_max(5, 11, 4)
mut += 1
# C15. Lemma R6 with t + 5 <= 4|A|: rejected by M = 3, A = {1,2,3}, t = 7.
assert avoids([1, 2, 3], 7) and 7 + 5 <= 4 * 3
mut += 1


def n1(c):
    n = max(ceil(1 / (2 * c - 1)), ceil(Fraction(8) / c))
    return n if n % 2 else n + 1


cgrid = sorted({Fraction(p, q) for q in range(3, 40) for p in range(q) if Fraction(1, 2) < Fraction(p, q) < 1})
# C16. Corollary 7 without "floor(cn) even": some c in (1/2, 2/3] and odd n >= n1(c) has floor(cn) odd and F > floor(N/2).
bad = [(c, n) for c in cgrid if c <= Fraction(2, 3) for n in range(n1(c), 60, 2)
       if floor(c * n) % 2 == 1 and (floor(c * n), n) in grid and grid[(floor(c * n), n)]]
assert bad, "parity mutation not detected"
mut += 1
# C17. Corollary 7 without n >= 8/c: some c and odd n >= 1/(2c-1) with floor(cn) even in {4, 6} has F > floor(N/2).
bad = [(c, n) for c in cgrid for n in range(max(1, ceil(1 / (2 * c - 1))), 16, 2)
       if floor(c * n) in (4, 6) and (floor(c * n), n) in grid and grid[(floor(c * n), n)]]
assert bad, "threshold mutation not detected"
mut += 1


def corrupted_out(src, edits, args):
    """Apply text edits to a C checker, run it, and return its standard output."""
    text = open(os.path.join(HERE, src), encoding="utf-8").read()
    for old, new in edits:
        assert text.count(old) == 1, (src, old)
        text = text.replace(old, new)
    path = os.path.join(tmp, src)
    open(path, "w", encoding="utf-8").write(text)
    subprocess.run(["cc", "-O2", "-o", path[:-2], path], check=True)
    r = subprocess.run([path[:-2]] + args, capture_output=True, text=True)
    assert r.returncode == 0
    return r.stdout


# C18. checkE2.c with the set size lowered to N/2: it must report avoiding sets for N >= 8.
out = corrupted_out("checkE2.c", [("int k=N/2+1;", "int k=N/2;")], ["8", "12"])
assert all(" t=" in line for line in out.strip().splitlines()), out
mut += 1
# C19. testR.c with the size condition of Lemma R weakened to |A| >= (t+3)/4 - 1/2: it must report counterexamples for M >= 6.
out = corrupted_out("testR.c", [("int k1=(t+5+3)/4", "int k1=(t+1+3)/4")], ["6", "12"])
assert "counterexamples" in out, out
mut += 1
# C20. testR.c that silently skips M >= 6: the per-M instance counts that check.py asserts must expose it.
out = corrupted_out("testR.c", [("long inst=0, allnodes=0;", "long inst=0, allnodes=0; if(M>=6){ printf(\"M=%d instances=0 nodes=0\\n\",M); fprintf(stderr,\"M=%d done\\n\",M); continue; }")], ["6", "12"])
cnt = {int(a): int(b) for a, b in re.findall(r"^M=(\d+) instances=(\d+)", out, re.M)}
assert sorted(cnt) == list(range(6, 13)) and any(cnt[M] != sum(1 for t in range(2 * M + 1, 4 * M + 1, 2) if -(-(t + 5) // 4) <= M) for M in cnt), out
mut += 1
# C21. testR.c whose search returns at once for M >= 6 (instances still counted): the node counts check.py asserts must expose it.
out = corrupted_out("testR.c", [("  nodes++;\n  if(has(&S,t)) return;", "  nodes++; if(M>=6) return;\n  if(has(&S,t)) return;")], ["6", "12"])
nodes = {int(a): int(b) for a, b in re.findall(r"^M=(\d+) instances=\d+ nodes=(\d+)$", out, re.M)}
real = {6: 29, 7: 60, 8: 83, 9: 158, 10: 198, 11: 369, 12: 464}
assert sorted(nodes) == list(range(6, 13)) and all(nodes[M] < real[M] for M in nodes), out
mut += 1
# C22. Theorem OH with N = 11 allowed: rejected by F(11,17) > 5.
assert grid[(11, 17)] and avoid_exists(11, 17, 6)
mut += 1
# C23. Theorem OH with size (N-1)/2 instead of (N+1)/2: the evens avoid every odd t.
assert all(avoids(range(2, N + 1, 2), t) for N in range(15, 31, 2) for t in range(N + 2, 2 * N, 2))
mut += 1
# C24. Lemma Te with M >= 8: rejected at M = 8, t = 17.
assert avoid_with_max(8, 17, 5)
mut += 1
# C25. Lemma NA with N >= 11: an A in [1,11] with 11 in A, |A| = 6, avoids t = 17.
assert avoid_with_max(11, 17, 6)
mut += 1


def admissible(c, n):
    return n % 2 == 1 and (2 * c - 1) * n >= 1 and (1 - c) * n > 4 and c * n >= 16


# C26. Corollary 10 without cn >= 16: c = 13/20, n = 17 meets the other two conditions, N = 11, and F(11,17) > 5.
c = Fraction(13, 20)
assert not admissible(c, 17) and (2 * c - 1) * 17 >= 1 and (1 - c) * 17 > 4 and floor(c * 17) == 11 and grid[(11, 17)]
mut += 1
# C27. Corollary 10 with (1-c)n > 4 weakened to (1-c)n > 3: c = 17/21, n = 21 gives N = 17 and t = N + 4.
c = Fraction(17, 21)
assert not admissible(c, 21) and (1 - c) * 21 > 3 and (2 * c - 1) * 21 >= 1 and c * 21 >= 16 and floor(c * 21) == 17
assert grid[(17, 21)]
mut += 1
# C28. checkOH.c with the set size lowered to (N-1)/2: it must report avoiding sets in the range of Theorem OH.
out = corrupted_out("checkOH.c", [("K = (N + 1) / 2;", "K = (N - 1) / 2;")], ["15", "17"])
rowsOH = re.findall(r"^N=(\d+) t=(\d+) k=\d+ avoiding=(\d+)", out, re.M)
assert any(int(a) > 0 for N, t, a in rowsOH if 2 * int(t) >= 3 * int(N) + 1), out
mut += 1
# C29. checkOH.c that skips the targets of Theorem OH (still printing a line with 0 avoiding sets): the
# search-node counts that check.py asserts must expose it.
real = corrupted_out("checkOH.c", [], ["15", "17"])
fake = corrupted_out("checkOH.c", [("      dfs(N, (u128)1);", "      if (2 * T < 3 * N + 1) dfs(N, (u128)1);")], ["15", "17"])
nodes_of = lambda o: {(int(a), int(b)): int(c) for a, b, c in re.findall(r"^N=(\d+) t=(\d+) k=\d+ avoiding=\d+ nodes=(\d+)$", o, re.M)}
nr, nf = nodes_of(real), nodes_of(fake)
assert sorted(nr) == sorted(nf) and sum(nr.values()) != sum(nf.values()), (nr, nf)
assert all(a == "0" for N, t, a in re.findall(r"^N=(\d+) t=(\d+) k=\d+ avoiding=(\d+)", fake, re.M) if 2 * int(t) >= 3 * int(N) + 1)
mut += 1
# C30. lemmasOH_check.py with the range of Lemma Te starting at M = 8: it must report the failure.
assert corrupted("lemmasOH_check.py", [("for M in range(10, 29, 2):", "for M in range(8, 29, 2):")], [], "LEMMA Te FAILS 8")
mut += 1
assert mut == 30
print(f"C. mutations: {mut} of 30 deliberately wrong statements or corrupted checkers rejected")
print("stress passed: N <= 30 recomputed, boundary cases, 30 mutations")
