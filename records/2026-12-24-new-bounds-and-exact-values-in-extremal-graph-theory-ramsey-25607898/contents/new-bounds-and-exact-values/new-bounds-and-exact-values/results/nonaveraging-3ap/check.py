#!/usr/bin/env python3
"""Standalone checker for the nonaveraging (3-AP-free) set certificates in this directory.

python3 stdlib only.  Usage (from anywhere):
    python3 check.py            # full check, prints a report, exit code 0 iff everything passes
    python3 check.py --quick    # skip the small-n A304884 sanity recomputation

What is checked
  (a) certificates/a_m_improved_sets.txt : every line "a(m)<=N (BEST.TXT T) via ...: x1 ... xm"
      - exactly m distinct integers, sorted, min = 1, max = N (so the set lies in {1..N})
      - no 3-term AP, tested twice by unrelated methods:
          1. pairwise: for x<y in S, 2y-x not in S
          2. big-integer convolution: with P(t) = sum_{x in S} t^x, the coefficient of t^(2y) in P(t)^2
             counts ordered pairs (x,z) in S^2 with x+z = 2y; S is 3-AP-free iff it is exactly 1 for every y in S
      - T equals the value for m in the snapshot reference/BEST.TXT, and N < T (strict improvement)
    certificates/a_m_new_records.txt : each line is also a line of a_m_improved_sets.txt
    certificates/a_m_table_1_1024.txt : 'ours' equals the certified N where improved, BEST.TXT otherwise;
      the BEST column matches the snapshot; class counts are reported.  (The closure_only column is
      reported by the authors' composition engine and is NOT certified here.)
  (b) certificates/A304884_n80_102.txt : every witness has a(n) distinct residues mod n and no nontrivial
      3-AP in Z_n (x+z = 2y mod n with x,y,z not all equal), tested twice (triple loop, and a,a+d,a+2d loop).
      This certifies only the LOWER bound A304884(n) >= a(n).  Upper bounds are NOT checked.
  (c) sanity check of the Z_n convention: exhaustive Python search of A304884(n) for 1 <= n <= 50,
      compared with the OEIS data.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "certificates")
REF = os.path.join(HERE, "reference")

# OEIS A304884 data, n = 1..79 (as of 2026-12-22, last edited 2018)
OEIS_A304884 = [int(t) for t in (
    "1,2,2,2,2,2,3,3,4,4,4,4,4,4,4,4,5,5,6,5,6,6,6,6,7,7,8,8,8,8,8,8,8,8,"
    "9,8,10,8,10,9,9,9,9,9,10,10,10,10,10,10,11,12,11,11,11,11,12,11,12,"
    "12,13,12,13,13,14,13,13,13,14,14,14,14,14,14,14,14,14,14,15").split(",")]

failures = []


def fail(msg):
    failures.append(msg)
    print("FAIL:", msg)


# ---------------------------------------------------------------- (a) integer sets
def ap_free_pairwise(xs):
    s = set(xs)
    for i, x in enumerate(xs):
        for y in xs[i + 1:]:
            if 2 * y - x in s:
                return (x, y, 2 * y - x)
    return None


def ap_free_convolution(xs):
    m = len(xs)
    bits = (2 * m).bit_length() + 1          # each coefficient of P^2 is <= m < 2^bits
    P = 0
    for x in xs:
        P |= 1 << (x * bits)
    Q = P * P
    mask = (1 << bits) - 1
    for y in xs:
        if (Q >> (2 * y * bits)) & mask != 1:
            return y
    return None


def load_best(path):
    best = {}
    for line in open(path, encoding="latin-1"):
        p = line.split()
        if len(p) >= 2:
            best[int(p[0])] = int(p[1])
    return best


LINE_RE = re.compile(r"^a\((\d+)\)<=(\d+) \(BEST\.TXT (\d+)\)[^:]*:\s*([\d ]+)$")


def check_integer_sets(best):
    path = os.path.join(CERT, "a_m_improved_sets.txt")
    certified = {}
    lines = {}
    nlines = 0
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        nlines += 1
        mm = LINE_RE.match(line)
        if not mm:
            fail("unparsable line: " + line[:60])
            continue
        m, N, T = int(mm[1]), int(mm[2]), int(mm[3])
        xs = [int(t) for t in mm[4].split()]
        tag = "a(%d)<=%d" % (m, N)
        if m in certified:
            fail(tag + " duplicate m")
        if len(xs) != m:
            fail(tag + " has %d elements" % len(xs))
        if len(set(xs)) != len(xs) or xs != sorted(xs):
            fail(tag + " not strictly increasing")
        if xs[0] != 1 or xs[-1] != N:
            fail(tag + " min/max = %d/%d" % (xs[0], xs[-1]))
        bad = ap_free_pairwise(xs)
        if bad:
            fail(tag + " contains 3-AP %s" % (bad,))
        bad2 = ap_free_convolution(xs)
        if bad2 is not None:
            fail(tag + " convolution test fails at middle term %d" % bad2)
        if (bad is None) != (bad2 is None):
            fail(tag + " the two AP tests disagree")
        if best.get(m) != T:
            fail(tag + " claims BEST.TXT %d but snapshot has %s" % (T, best.get(m)))
        if not N < best.get(m, 0):
            fail(tag + " does not beat BEST.TXT %s" % best.get(m))
        certified[m] = N
        lines[line] = m
    print("(a) a_m_improved_sets.txt: %d lines, %d distinct m, each a valid 3-AP-free m-subset of {1..N} "
          "with N < BEST.TXT (pairwise and convolution tests)" % (nlines, len(certified)))
    gain = sum(best[m] - N for m, N in certified.items())
    print("    total gain over BEST.TXT: %d; m range %d..%d" % (gain, min(certified), max(certified)))

    # new records file
    nr = []
    for line in open(os.path.join(CERT, "a_m_new_records.txt")):
        line = line.strip()
        if not line:
            continue
        if line not in lines:
            fail("new-record line not found verbatim in a_m_improved_sets.txt: " + line[:40])
        else:
            m = lines[line]
            nr.append("a(%d)<=%d (BEST.TXT %d)" % (m, certified[m], best[m]))
    print("    a_m_new_records.txt: %d lines, all present verbatim in the certified file:" % len(nr))
    for s in nr:
        print("      " + s)

    # table consistency
    counts = {}
    seen = set()
    for line in open(os.path.join(CERT, "a_m_table_1_1024.txt")):
        if line.startswith("#") or not line.strip():
            continue
        p = line.split("|")[0].split()
        m, ours, T, clos, cl = int(p[0]), int(p[1]), int(p[2]), int(p[3]), p[4]
        seen.add(m)
        if T != best[m]:
            fail("table m=%d BEST column %d != snapshot %d" % (m, T, best[m]))
        if m in certified:
            if ours != certified[m]:
                fail("table m=%d ours=%d but certificate gives %d" % (m, ours, certified[m]))
            exp = "NEW" if clos > ours and clos >= T else ("CORRECTION" if clos == ours else "CORRECTION+NEW")
            if cl != exp:
                fail("table m=%d class %s expected %s" % (m, cl, exp))
        else:
            if ours != best[m] or cl != "same":
                fail("table m=%d claims %d/%s without certificate" % (m, ours, cl))
        if clos < ours:
            fail("table m=%d closure_only %d < ours %d" % (m, clos, ours))
        counts[cl] = counts.get(cl, 0) + 1
    if seen != set(range(1, 1025)):
        fail("table does not cover m=1..1024")
    print("    a_m_table_1_1024.txt consistent with certificates and snapshot; classes:",
          ", ".join("%s=%d" % kv for kv in sorted(counts.items())))
    return certified


# ---------------------------------------------------------------- (b) Z_n witnesses
def zn_free_triples(n, S):
    st = set(S)
    for x in st:
        for z in st:
            for y in st:
                if (x + z - 2 * y) % n == 0 and not (x == y == z):
                    return (x, y, z)
    return None


def zn_free_steps(n, S):
    st = set(S)
    for a in st:
        for d in range(1, n):
            if (a + d) % n in st and (a + 2 * d) % n in st:
                return (a, d)
    return None


def check_zn():
    rows = []
    for line in open(os.path.join(CERT, "A304884_n80_102.txt")):
        if line.startswith("#") or not line.strip():
            continue
        mm = re.match(r"n=(\d+) a=(\d+) .*:\s*([\d ]+)$", line.strip())
        if not mm:
            fail("unparsable Z_n line " + line[:40])
            continue
        n, a = int(mm[1]), int(mm[2])
        S = [int(t) % n for t in mm[3].split()]
        ok = len(S) == a and len(set(S)) == a
        b1, b2 = zn_free_triples(n, S), zn_free_steps(n, S)
        if b1 or b2 or not ok:
            fail("Z_%d witness invalid (size ok=%s, triple=%s, step=%s)" % (n, ok, b1, b2))
        rows.append((n, a))
    print("(b) A304884 witnesses: %d values of n (%d..%d), every witness valid => lower bounds certified:"
          % (len(rows), rows[0][0], rows[-1][0]))
    print("    " + " ".join("a(%d)>=%d" % r for r in rows))
    print("    upper bounds (a(n)+1 impossible) are NOT checked by this script: computed, not yet certified.")
    return rows


# ---------------------------------------------------------------- (c) convention sanity check
def a304884_exhaustive(n):
    """max size of a subset of Z_n with no nontrivial 3-AP; plain DFS with 0 in S (translation)."""
    best = [1]

    def conflicts(x, S):
        # forbidden residues created by adding x to S
        f = {x}
        if n % 2 == 0:
            f.add((x + n // 2) % n)
        for y in S:
            f.add((2 * y - x) % n)
            f.add((2 * x - y) % n)
            for w in range(n):  # w with 2w = x+y
                if (2 * w - x - y) % n == 0:
                    f.add(w)
        return f

    def dfs(S, cand):
        if len(S) > best[0]:
            best[0] = len(S)
        if len(S) + len(cand) <= best[0]:
            return
        for i, x in enumerate(cand):
            if len(S) + len(cand) - i <= best[0]:
                return
            f = conflicts(x, S)
            dfs(S + [x], [c for c in cand[i + 1:] if c not in f])

    if n == 1:
        return 1
    dfs([0], [c for c in range(1, n) if c not in conflicts(0, [])])
    return best[0]


def check_convention(nmax=50):
    mism = []
    for n in range(1, nmax + 1):
        v = a304884_exhaustive(n)
        if v != OEIS_A304884[n - 1]:
            mism.append((n, v, OEIS_A304884[n - 1]))
    print("(c) convention check: exhaustive A304884(n), n=1..%d, vs OEIS: mismatches %s" % (nmax, mism or "none"))
    for n, v, o in mism:
        if n == 2:
            print("    n=2: OEIS lists 2, but {0,1} in Z_2 contains 0,1,0 (d=1), the same kind of progression the OEIS "
                  "example uses for n=10 (4,9,4); with that convention the value is 1.  Edge case, affects n=2 only.")
        else:
            fail("convention mismatch at n=%d: %d vs OEIS %d" % (n, v, o))


def main():
    t0 = time.time()
    print("check.py: nonaveraging (3-AP-free) set certificates")
    best = load_best(os.path.join(REF, "BEST.TXT"))
    print("reference/BEST.TXT snapshot: %d entries (m=%d..%d)" % (len(best), min(best), max(best)))
    check_integer_sets(best)
    check_zn()
    if "--quick" not in sys.argv:
        check_convention()
    print("elapsed %.1f s" % (time.time() - t0))
    if failures:
        print("RESULT: %d FAILURE(S)" % len(failures))
        sys.exit(1)
    print("RESULT: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
