"""Referee: brute-force check of the B_n tensor-square multiplicities against ref_classsum.
Characters of B_n built from scratch as induced characters (sum over invariant coordinate subsets),
class sizes counted by enumerating all 2^n n! group elements, orthonormality asserted.
Written by an AI model (independently of the author); the assert guard, REF_BIN and the final assertion were added for the archive."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import itertools, os, sys, subprocess
from fractions import Fraction
from collections import Counter
from math import factorial

def parts(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for f in range(min(n, m), 0, -1):
        for r in parts(n - f, f): yield (f,) + r

def chi_sn_brute(lam, cyc):  # MN by rim hook removal on beta sets (independent small routine)
    if sum(lam) == 0: return 1
    k = cyc[0]; rest = cyc[1:]
    L = len(lam); beta = [lam[i] + L - 1 - i for i in range(L)]
    tot = 0
    for i, x in enumerate(beta):
        y = x - k
        if y < 0 or y in beta: continue
        h = sum(1 for z in beta if y < z < x)
        nb = sorted([z for z in beta if z != x] + [y], reverse=True)
        nl = tuple(v for v in (nb[t] - (L - 1 - t) for t in range(L)) if v > 0)
        tot += (-1) ** h * chi_sn_brute(nl, rest)
    return tot

def signed_cycles(s, p):
    n = len(p); seen = [False]*n; out = []
    for i in range(n):
        if seen[i]: continue
        c = []; x = i
        while not seen[x]: seen[x] = True; c.append(x); x = p[x]
        sg = 1
        for y in c: sg *= s[y]
        out.append((len(c), sg))
    return tuple(sorted(out, reverse=True))

def char_bip(al, be, cyc):  # induced character: assign whole cycles to the alpha-block or beta-block
    a = sum(al); tot = 0
    for mask in range(1 << len(cyc)):
        A = [cyc[i] for i in range(len(cyc)) if mask >> i & 1]
        B = [cyc[i] for i in range(len(cyc)) if not mask >> i & 1]
        if sum(l for l, _ in A) != a: continue
        sg = 1
        for _, s in B: sg *= s
        tot += chi_sn_brute(al, tuple(sorted([l for l, _ in A], reverse=True))) * chi_sn_brute(be, tuple(sorted([l for l, _ in B], reverse=True))) * sg
    return tot

n = int(sys.argv[1])
cls = Counter()
for p in itertools.permutations(range(n)):
    for s in itertools.product((1, -1), repeat=n):
        cls[signed_cycles(s, p)] += 1
order = sum(cls.values()); assert order == 2**n * factorial(n)
bips = [(al, be) for a in range(n + 1) for al in parts(a) for be in parts(n - a)]
assert len(bips) == len(cls)
tab = {bp: {c: char_bip(*bp, c) for c in cls} for bp in bips}
for x in bips:
    for y in bips:
        ip = sum(cls[c] * tab[x][c] * tab[y][c] for c in cls)
        assert ip == (order if x == y else 0), (x, y)
print(f"B_{n}: order {order}, {len(cls)} classes, {len(bips)} irreducibles orthonormal")
bad = checked = compared = zeros = 0
for al, be in bips:
    a, b = sum(al), sum(be)
    if a == 0 or b == 0: continue
    s = lambda t: ",".join(map(str, t))
    out = subprocess.run([os.environ.get("REF_BIN", "./ref_classsum"), s(al), s(be), str(min(a, b)), "-2"], capture_output=True, text=True).stdout
    vals = {}
    for line in out.splitlines():
        if line.startswith("VAL"):
            lhs, v = line[4:].split("=")
            j, rest = lhs.split(None, 1)
            g, d = rest.split("|")
            vals[(tuple(map(int, g.split())), tuple(map(int, d.split())))] = int(v)
    for ga, de in bips:
        true = sum(cls[c] * tab[(al, be)][c] ** 2 * tab[(ga, de)][c] for c in cls)
        assert true % order == 0; true //= order
        if sum(de) % 2 or sum(de) > 2 * min(a, b):
            ok = (true == 0) and (ga, de) not in vals
            zeros += 1
        else:
            ok = (vals.get((ga, de)) == true)
            compared += 1
        checked += 1; bad += (not ok)
        if not ok: print("MISMATCH", al, be, ga, de, true, vals.get((ga, de)))
print(f"B_{n}: {compared} multiplicities compared with the program and {zeros} forced zeros checked (both alpha, beta nonempty), mismatches {bad}")
assert bad == 0 and compared > 0 and zeros > 0 and compared + zeros == checked
