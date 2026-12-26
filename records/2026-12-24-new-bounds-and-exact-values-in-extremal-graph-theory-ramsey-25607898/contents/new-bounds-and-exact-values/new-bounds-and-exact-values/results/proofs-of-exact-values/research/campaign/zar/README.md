# z(23,25;2,2) = 121 and z(24,26;2,2) = 129, unconditionally

z(m,n) is the largest number of ones in an m x n 0/1 matrix in which no two columns share two rows (C4-free bipartite graph).
The proof uses counting only. It cites no table, no Afzaly-McKay list or maximum, and no SAT run.
`python3 check.py` (standard library, exact integers, about 2 s) checks everything stated as "computed" below.

**Lower bounds.** `../../results/zarankiewicz-rect/certs/z22_m23_n25_e121.g6` and `z22_m24_n26_e129.g6`; re-checked by `check.py`.
(The lower bounds were already in Borsik's 2025 BSc thesis.)

**Upper bounds.** Deleting ones keeps a matrix C4-free, so it is enough to exclude exactly e = 122 ones for (P,L) = (23,25), and
exactly e = 130 for (24,26), where P = number of rows and L = number of columns.

## 1. The column sequences
Suppose such a matrix exists, with column sums d_1 >= ... >= d_L. Two columns share at most one row, so equally two rows share at
most one column, so sum C(d_j,2) <= C(P,2). `check.py` lists every non-increasing integer sequence with 0 <= d_j <= P, sum e and this
property: **524** for (23,25), **495** for (24,26). The search fixes one column at a time and prunes only when the remaining sum is
unreachable or when convexity already forces the pair count over C(P,2). So the list is complete. No assumption is made about row sums.

## 2. Row types and the counting system
Fix a sequence with distinct column sizes k_1 > k_2 > ..., where n_i columns have size k_i. The *type* of a row is t = (t_1, t_2, ...),
with t_i the number of its ones in columns of size k_i. Let x_t be the number of rows of type t. Then:

- (reach) sum_i t_i (k_i - 1) <= P - 1, because the other rows met through different columns of one row are different; also t_i <= n_i.
- sum_t x_t = P and sum_t x_t t_i = k_i n_i.
- sum_t x_t C(t_i,2) <= C(n_i,2) and, for i != j, sum_t x_t t_i t_j <= n_i n_j, because each pair of columns shares at most one row.

## 3. Certificates
For a sequence, a certificate is a set of integers alpha, beta_i, gamma_i >= 0, delta_ij >= 0. Put
F(t) = alpha + sum beta_i t_i + sum gamma_i C(t_i,2) + sum delta_ij t_i t_j. If F(t) >= 0 for every type allowed by (reach), then
0 <= sum_t x_t F(t) <= alpha P + sum beta_i k_i n_i + sum gamma_i C(n_i,2) + sum delta_ij n_i n_j =: TOT.
If TOT < 0, the sequence is impossible.

Computed: `farkas_24_26_130.jsonl` refutes all 495 sequences, so **z(24,26) <= 129**. `farkas_23_25_122.jsonl` refutes 523 of 524.
The one left has 3 columns of size 6, 16 of size 5 and 6 of size 4.

## 4. The last sequence for (23,25)
Write types as (t_6, t_5, t_4). With F >= 0 and TOT >= 0 as above, x_t F(t) <= TOT bounds each x_t. `survivor_bounds.jsonl` does this for
all types. Only 10 types can occur, and trying all values within the bounds leaves exactly 6 solutions (in `CHECK_OUTPUT.txt`).

In all six, no row has t_6 = 3 and exactly three rows have t_6 = 2. Two 6-columns share at most one row, so these three *double* rows
are the pairwise meets AB, AC, BC of the three 6-columns A, B, C. Any two double rows already share a 6-column, so **no 4-column
contains two double rows**. Let D be the sum of t_4 over the double rows. Then D <= 6, the number of 4-columns.

- Five solutions have D = 7 or 8, which is impossible.
- The sixth has D = 6, so every 4-column contains exactly one double row. It also has a row p of type (1,2,3), on A say. A 4-column through
  p cannot contain AB or AC, since those share A with p, so it contains BC. But p lies on three 4-columns, and two of them would
  share both p and BC. Impossible.

So **z(23,25) <= 121**. QED

## Checks
- `test_filter.py`: the same filter (written with OR-tools, separate from `check.py`) accepts all 79 known extremal graphs of
  `zarankiewicz-rect/certs`, in both orientations, so it does not refute anything known to exist.
- `REFEREE.md`: report of a separate agent.
- `gen_*.py` produced the certificates (OR-tools, HiGHS). They need not be trusted.

`certified.csv` and `deps.csv` follow the campaign layout; there is no CNF, so the hash columns hold the certificate file.
Prior art: `PRIOR_ART.md`.
