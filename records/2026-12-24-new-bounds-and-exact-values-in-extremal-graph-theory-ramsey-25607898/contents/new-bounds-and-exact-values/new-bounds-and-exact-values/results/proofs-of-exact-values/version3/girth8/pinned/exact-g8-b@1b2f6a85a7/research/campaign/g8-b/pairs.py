#!/usr/bin/env python3
"""Enumerate pairs (column degrees D, row degrees R) for an m x n girth >= 8 graph with exactly e edges, min column degree
>= colmin >= 1 and min row degree >= rowmin >= 1, dropping only pairs that violate a counting lemma.
LEMMA (distance 3).  Let G be bipartite, girth >= 8.  Fix a row i.  Walk i - column j - row k - column l without
  backtracking (j in N(i), k in N(j)-i, l in N(k)-j).  All rows k met are distinct and all columns l met are distinct and
  not in N(i): two walks to one end point, or l in N(i), would close a cycle of length <= 6.  Hence
     sum_{j in N(i)} sum_{k in N(j)-i} (R_k - 1) <= n - R_i,   and dually for a column.
FILTERS (consequences):
  F1  for every row i, with r = R_i: (sum of the r smallest D_j - 1) * (min R - 1) <= n - r; dually for every column.
  F2  summing over all rows: sum over edges (R_i-1)(D_j-1) = sum over ordered row walks of length 2 ... <= m n - e, because
      sum_i sum_{j in N(i)} sum_{k in N(j)-i} (R_k-1) = sum_k (R_k-1) sum_{j in N(k)} (D_j-1).
      The left side is at least the anti-sorted pairing: the multiset {R_i - 1, repeated R_i times}, non-increasing, against
      {D_j - 1, repeated D_j times}, non-decreasing (rearrangement inequality).
  F3  (deletion) for 0 <= s,t <= SM = 4: deleting the s rows and t columns of smallest degree removes at most the sum of their degrees and leaves
      an (m-s) x (n-t) girth-8 graph, so that sum is >= e - U(m-s,n-t), where U is an assumed upper bound on ex.  The bounds used are
      returned by f3_inputs and must be listed as assumptions."""
from run_types import seqs
def f1(A, B):      # vertices with degrees A, other side B; other side size len(B)
    s = [0]
    for d in sorted(B): s.append(s[-1] + d - 1)
    lo = min(A) - 1
    return all(r <= len(B) and s[r] * lo <= len(B) - r for r in set(A))
def f2(R, D, e):
    a = sorted((r - 1 for r in R for _ in range(r)), reverse=True); b = sorted(d - 1 for d in D for _ in range(d))
    return sum(x * y for x, y in zip(a, b)) <= len(R) * len(D) - e
SM = 4
def f3_table(m, n, e, U):
    return [(s, t, e - U[min(m - s, n - t), max(m - s, n - t)]) for s in range(SM + 1) for t in range(SM + 1) if s + t]
def f3_inputs(m, n, U): return {(min(m - s, n - t), max(m - s, n - t)) for s in range(SM + 1) for t in range(SM + 1) if s + t}
def f3(R, D, F):      # R, D non-increasing
    a, b = R[::-1], D[::-1]
    return all(sum(a[:s]) + sum(b[:t]) >= k for s, t, k in F)
def pairs(m, n, e, cm, rm, U):
    F = f3_table(m, n, e, U)
    Rs = list(seqs(m, e, rm, n))
    for D in seqs(n, e, cm, m):
        for R in Rs:
            if f3(R, D, F) and f1(R, D) and f1(D, R) and f2(R, D, e): yield D, R
if __name__ == '__main__':
    from run_plan import load, job, C
    U, P = load()
    for s in open(C + '/cells.txt').read().split():
        m, n, e, cm, rm, c, r = job(*map(int, s.split(',')), U, P); L = list(pairs(m, n, e, cm, rm, U))
        print(s, (m, n, e, cm, rm), 'col types', len({tuple(D) for D, R in L}), 'of', sum(1 for _ in seqs(n, e, cm, m)), 'pairs', len(L), flush=True)
