#!/usr/bin/env python3
"""Finite tables and closed-form checks of Sections 2.2.4, 2.3 and 2.4.1-2.4.2 of arXiv:2611.34855v1, recomputed
from the manuscript text in exact arithmetic.  Standard library only; nothing is read from any file.

What is covered (and nothing more):
  A. Table 1 and the first row of the table of Section 2.4.2: the number of ADE root types of every rank 1..18.
  B. Section 2.4.1: the two root-line inequalities for every type of rank <= 5; survivors and their bounds.
  C. Section 2.4.2: the closed-form bounds for A6..A10, D6, D7, the two rank-six energies, and the internal
     consistency of the three rows of the count table (the middle and last rows themselves are NOT recomputed).
  D. Section 2.3: the contribution table after Lemma 2.7 (by enumeration of all admissible sign-word sets), the
     triple-capacity lists of Sections 2.3.1 and 2.3.2, the table of Section 2.3.2, and the list of part sizes
     and capacities of Section 2.3.3.

This does NOT check the prose of Proposition 2.8: it checks the finite tables and numbers that the prose
quotes.  Every reference number is typed from the text.  Exit status 0 only if every check passes.
"""
import itertools
import sys
from fractions import Fraction as Fr
from math import comb

FAILS = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAILS.append(msg)
    return bool(cond)


# ---------------------------------------------------------------- numbers typed from the manuscript TEXT
TABLE1 = {"1-5": [1, 2, 3, 6, 9], "6-15": 1794, "16": 815, "17": 1137, "18": 1599}
ROW_ALL = [16, 24, 39, 57, 88, 128, 193, 276, 403, 570]             # ranks 6..15, total 1794
ROW_POSITIVE = [15, 22, 34, 48, 70, 99, 141, 189, 237, 242]         # total 1097
ROW_SUPPORT = [10, 19, 32, 46, 68, 98, 140, 188, 236, 241]          # total 1078
ROW_TOTALS = (1794, 1097, 1078)
RANK5_SURVIVORS = {"A5": 39, "D5": 35}                              # "Root incidence leaves A5, D5; bounds 39, 35."
IRREDUCIBLE_BOUNDS = {("A", 6): 36, ("A", 7): 34, ("A", 8): 34, ("A", 9): 34, ("A", 10): 33,
                      ("D", 6): 33, ("D", 7): 31}
RANK6_ENERGIES = {"A1^4 A2": 104, "A1^2 A2^2": 88}
CONTRIBUTION = {2: [0, 6, -8], 3: [0, 6, 0, -18, -48], 5: [0, 0, -8, -24, -48, -80]}
RANK9_M = [8, 8, 7, 8, 9, 10, 6, 4, 0]                              # a = 1..9
RANK10_M = [12, 9, 10, 10, 12, 13, 10, 8, 4, 0]                     # a = 1..10
RANK10_TABLE = {(1, 2, 3, 4): (12, 12, 6, 0), (1, 3, 3, 3): (12, 6, 6, 6), (2, 2, 2, 4): (6, 12, 12, 0),
                (2, 2, 3, 3): (8, 14, 8, 8), (3, 0, 1, 6): (12, 12, 6, 0), (3, 0, 3, 4): (0, 24, 6, 0),
                (3, 1, 2, 4): (0, 18, 12, 0), (3, 1, 3, 3): (0, 18, 6, 6), (3, 2, 2, 3): (0, 12, 12, 6)}
RANK10_TABLE_M11 = {(2, 2, 3, 3): (6, 10, 4, 4)}
RANK11_PARTS = [(2, 1, 4, 4), (2, 2, 3, 4), (1, 2, 4, 4), (0, 3, 4, 4)]
RANK11_CAPACITY = [12, 13, 13, 12]

IRR = [("A", n) for n in range(1, 19)] + [("D", n) for n in range(4, 19)] + [("E", 6), ("E", 7), ("E", 8)]


def types_of_rank(r):
    out = []

    def rec(start, rem, acc):
        if rem == 0:
            out.append(tuple(acc))
            return
        for i in range(start, len(IRR)):
            if IRR[i][1] <= rem:
                rec(i, rem - IRR[i][1], acc + [IRR[i]])

    rec(0, r, [])
    return out


def name(tp):
    out = []
    for key, grp in itertools.groupby(tp):
        k = len(list(grp))
        out.append(f"{key[0]}{key[1]}" + (f"^{k}" if k > 1 else ""))
    return " ".join(out)


def coxeter(t, n):
    return n + 1 if t == "A" else (2 * n - 2 if t == "D" else {6: 12, 7: 18, 8: 30}[n])


def B(d):
    """(3): n <= B(d) = floor(24 d / (25 - d))."""
    return (24 * d) // (25 - d)


def root_energy(tp):
    """Section 2.4.1: R = number of root lines; a root line of a component with Coxeter number h_j has
    R - 2 h_j + 3 orthogonal root lines.  Returns (min_j (R - 2h_j + 3), sum_j d_j max(0, 60 - 8 (R - 2h_j + 3)))."""
    R = sum(n * coxeter(t, n) for t, n in tp) // 2
    perp = [R - 2 * coxeter(t, n) + 3 for t, n in tp]
    return min(perp), sum(n * max(0, 60 - 8 * p) for (t, n), p in zip(tp, perp))


def main():
    # ------------------------------------------------------------ A. type counts
    counts = [len(types_of_rank(r)) for r in range(1, 19)]
    check(counts[:5] == TABLE1["1-5"], f"Table 1: ADE types of ranks 1..5: {counts[:5]} (paper: 1, 2, 3, 6, 9)")
    check(counts[5:15] == ROW_ALL and sum(counts[5:15]) == TABLE1["6-15"] == ROW_TOTALS[0],
          f"Table 1 and Section 2.4.2: ranks 6..15: {counts[5:15]}, total {sum(counts[5:15])} (paper: {ROW_ALL}, 1794)")
    check(counts[15] == TABLE1["16"] and counts[16] == TABLE1["17"] and counts[17] == TABLE1["18"],
          f"Table 1: ranks 16, 17, 18: {counts[15:]} (paper: 815, 1137, 1599)")

    # ------------------------------------------------------------ B. ranks <= 5
    surv = []
    for r in range(1, 6):
        for tp in types_of_rank(r):
            lo, en = root_energy(tp)
            if lo >= 2 and en <= 84:
                surv.append(name(tp))
    check(sorted(surv) == sorted(RANK5_SURVIVORS),
          f"Section 2.4.1: of the {sum(counts[:5])} types of rank <= 5 exactly {sorted(surv)} satisfy "
          f"R - 2h_j + 3 >= 2 and 84 >= sum_j d_j max(0, 60 - 8(R - 2h_j + 3)) (paper: only A5, D5 remain)")
    check(B(6) + 6 + B(13) == RANK5_SURVIVORS["A5"] and 2 + B(6) + B(13) == RANK5_SURVIVORS["D5"]
          and RANK5_SURVIVORS["A5"] < 58 and RANK5_SURVIVORS["D5"] < 58,
          f"Section 2.4.1: B(6)+6+B(13) = {B(6) + 6 + B(13)} and 2+B(6)+B(13) = {2 + B(6) + B(13)} (paper: 39, 35)")

    # ------------------------------------------------------------ C. Section 2.4.2 closed forms
    ok = True
    vals = {}
    for (t, d), ref in IRREDUCIBLE_BOUNDS.items():
        if t == "A":
            v = B(d + 1) + B(18 - d) + int(Fr(4) + Fr(8, d - 1))        # floor(4 + 8/(d-1))
        else:
            v = 2 + B(d + 1) + B(18 - d)
        vals[f"{t}{d}"] = v
        ok = ok and v == ref and v < 58
    check(ok, f"Section 2.4.2: bounds for A6..A10, D6, D7: {vals} (paper: 36, 34, 34, 34, 33 and 33, 31)")
    e = {name(tp): root_energy(tp)[1] for tp in types_of_rank(6)}
    check(all(e[k] == v and v > 84 for k, v in RANK6_ENERGIES.items()),
          f"Section 2.4.2: root-energy lower bounds of A1^4 A2 and A1^2 A2^2: "
          f"{[e[k] for k in RANK6_ENERGIES]} (paper: 104, 88; both > 84)")
    diff = [a - b for a, b in zip(ROW_POSITIVE, ROW_SUPPORT)]
    expect = []
    for r in range(6, 16):
        n = 1                                                          # the pure type A1^r
        n += sum(1 for (t, d) in IRREDUCIBLE_BOUNDS if d == r)
        n += 2 if r == 6 else 0
        expect.append(n)
    check(sum(ROW_ALL) == ROW_TOTALS[0] and sum(ROW_POSITIVE) == ROW_TOTALS[1] and sum(ROW_SUPPORT) == ROW_TOTALS[2]
          and diff == expect and sum(diff) == 19,
          f"Section 2.4.2: the printed rows sum to 1794, 1097, 1078 and differ exactly by the ten pure types, "
          f"A6..A10, D6, D7 and the two rank-six types, rank by rank {diff} (the rows 1097 and 1078 themselves "
          f"are NOT recomputed here)")

    # ------------------------------------------------------------ D. Section 2.3
    # contribution table: lines on one support I with a common residual z, |z|^2 = 5 - |I|; sign words p in
    # {+-1}^I; two lines have inner product (p, p') + 5 - |I| in {+-1}.  Contribution to ||Z||_F^2 - 4B:
    # (5 - |I|) ||sum p||^2 - 8 #{pairs of words at Hamming distance 2}.  For |I| = 5 the residual vanishes;
    # orient to even weight, all pairs are at distance 2.
    ok = True
    seen = {}
    for s in (2, 3, 5):
        words = list(itertools.product((1, -1), repeat=s))
        if s == 5:
            words = [w_ for w_ in words if sum(1 for x in w_ if x < 0) % 2 == 0]
        row = []
        a = 0
        while True:
            vals_a = set()
            for sub in itertools.combinations(words, a):
                good = True
                pairs2 = 0
                for u, v in itertools.combinations(sub, 2):
                    ip = sum(x * y for x, y in zip(u, v)) + 5 - s
                    if ip not in (1, -1):
                        good = False
                        break
                    if sum(1 for x, y in zip(u, v) if x != y) == 2:
                        pairs2 += 1
                if good:
                    tot = [sum(col) for col in zip(*sub)] if sub else [0] * s
                    vals_a.add((5 - s) * sum(x * x for x in tot) - 8 * pairs2)
            if not vals_a:
                break
            row.append(sorted(vals_a))
            a += 1
        seen[s] = row
        ok = ok and row == [[x] for x in CONTRIBUTION[s]]
    check(ok, f"Lemma 2.7 / contribution table: all admissible sign-word sets enumerated; values by number of "
              f"lines: size 2 {seen[2]}, size 3 {seen[3]}, size 5 {seen[5]} (paper: {CONTRIBUTION}); the largest "
              f"numbers of lines are 2, 4, 5")

    def P(s):
        """Upper bound for linear triple systems on s points (Section 2.3.2)."""
        if s <= 0:
            return 0
        if s == 5:
            return 2
        return (s * ((s - 1) // 2)) // 3

    m9 = []
    for a in range(1, 10):
        b = 9 - a
        inside = 0 if b < 3 else P(b)
        m9.append(min(comb(a, 2), b * (a // 2)) + inside)
    check(m9 == RANK9_M, f"Section 2.3.1: triple capacities for a = 1..9: {m9} (paper: {RANK9_M})")
    m10 = [P(10 - a) + min(comb(a, 2), (10 - a) * (a // 2)) for a in range(1, 11)]
    check(m10 == RANK10_M, f"Section 2.3.2: triple capacities for a = 1..10: {m10} (paper: {RANK10_M})")

    # table of Section 2.3.2
    rows10, rows11 = {}, {}
    for n0 in range(0, 11):
        for n1 in range(0, 11):
            for n2 in range(max(n1, 1), 11):
                n3 = 10 - n0 - n1 - n2
                if n3 < n2:
                    continue
                n = (n0, n1, n2, n3)
                cap = [P(n0)] + [min(comb(n[i], 2), n0 * (n[i] // 2)) for i in (1, 2, 3)] + \
                      [min(n[1] * n[2], n[1] * n[3], n[2] * n[3])]
                if n == (1, 3, 3, 3):
                    cap[4] = 7                                          # "we can strengthen h <= 9 to h <= 7"
                for m, store in ((10, rows10), (11, rows11)):
                    if sum(cap) < m:
                        continue
                    best = [None] * 4
                    for l0 in range(cap[0] + 1):
                        for l1 in range(cap[1] + 1):
                            for l2 in range(cap[2] + 1):
                                for l3 in range(cap[3] + 1):
                                    h = m - l0 - l1 - l2 - l3
                                    if h < 0 or h > cap[4]:
                                        continue
                                    ls = (l1, l2, l3)
                                    C0 = sum(comb(x, 2) for x in n) - 3 * l0 - l1 - l2 - l3
                                    Cs = [C0]
                                    for i in (1, 2, 3):
                                        j, k = [x for x in (1, 2, 3) if x != i]
                                        Cs.append(n0 * n[i] + n[j] * n[k] - 2 * ls[i - 1] - h)
                                    for t in range(4):
                                        if best[t] is None or Cs[t] > best[t]:
                                            best[t] = Cs[t]
                    store[n] = tuple(2 * x for x in best)
    check(rows10 == RANK10_TABLE,
          f"Section 2.3.2 table, m = 10: partitions with capacity >= 10 and the four bounds for d: "
          f"{len(rows10)} rows, all equal to the paper's nine rows: {rows10 == RANK10_TABLE}")
    check(rows11 == RANK10_TABLE_M11, f"Section 2.3.2 table, m = 11: {rows11} (paper: only (2,2,3,3) with (6,10,4,4))")

    parts = []
    for z in range(0, 12):
        for a in range(0, 12):
            for b in range(a, 12):
                c = 11 - z - a - b
                if c < b:
                    continue
                if sum(x % 2 for x in (a, b, c)) > 1:                   # ab + ac + bc even
                    continue
                if a + b >= 5 and b + c <= 8:
                    parts.append((z, a, b, c))
    caps = []
    for (z, a, b, c) in RANK11_PARTS:
        caps.append(sum(min(comb(x, 2), z * (x // 2)) for x in (a, b, c)) + a * b)
    check(sorted(parts) == sorted(RANK11_PARTS) and caps == RANK11_CAPACITY,
          f"Section 2.3.3: part sizes (z,a,b,c) {sorted(parts)} with triple capacities {caps} "
          f"(paper: {RANK11_PARTS}, {RANK11_CAPACITY})")
    ok = True
    for b in range(1, 5):
        for T in range(0, 8 * comb(b, 2) + 1):
            if Fr((T - 16 * b) ** 2, b) + Fr((2 + 16 * b - T) ** 2, 18 - b) <= 84:
                ok = False
    check(ok and all((11 - b) * (b // 2) <= 8 for b in range(9, 12)),
          "Section 2.3.3: a check word of weight b <= 4 is impossible (84 < (T-16b)^2/b + (2+16b-T)^2/(18-b) for "
          "every T <= 8 C(b,2)), and weight b >= 9 allows at most (11-b) floor(b/2) <= 8 triples")

    if FAILS:
        print(f"{len(FAILS)} CHECK(S) FAILED:", flush=True)
        for m in FAILS:
            print("  FAIL " + m, flush=True)
        sys.exit(1)
    print("THEOREM 2.4 TABLE CHECKS PASSED (Sections 2.2.4, 2.3 tables, 2.4.1, closed forms of 2.4.2)", flush=True)


if __name__ == "__main__":
    main()
