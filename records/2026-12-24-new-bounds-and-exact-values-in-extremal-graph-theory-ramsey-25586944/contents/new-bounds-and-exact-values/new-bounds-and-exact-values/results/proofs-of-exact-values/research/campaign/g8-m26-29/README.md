# g8-m26-29: ex(m,n;{C4,C6}) for the targets with m >= 26

**This folder claims exactly one cell: ex(26,26) <= 87, assuming ex(25,26) <= 85.** It is an implication, not an unconditional result, until ex(25,26) <= 85 is certified.
A separate referee accepted Lemmas 0-5, the chain below, the code of commit 0573830 and this ledger (`REFEREE.md`). The folder is frozen.

**The ledger must contain 257 cases.** That number is not chosen by the driver: it is the number of (shape, sizes) pairs allowed by Lemmas 1-4 for M = N = 26, E = 88, r2 = c2 = 0.
`python3 shapes.py 26 26 88` lists them (94 shapes, 257 cases). The referee's own enumeration, written from the lemmas without importing `shapes.py`, gives the same 257 (`referee/`). A check of this
folder must recompute the list and compare it with the (shape, sizes) keys of `cases_26_26_88.csv`; it must not trust the count printed by `run_root.py`.

The other cells of the chain are **not** claimed here. (26,27) was run and left 3 of 372 cases open. All of them are now handled in `../g8-m26-29-lp/` with zar's certificate method.
Lemma 6 and the second phase of `run_root.py` were added after the review, are not refereed, and are not used for (26,26).

## The chain
Rows = m-side, columns = n-side. "del" is deletion of a vertex of minimum degree. For a SAT job, e = g+1.

| step | statement | uses |
|---|---|---|
| 1 | ex(26,26) <= 87, SAT e=88 | (25,26)<=85 |
| 2 | ex(26,27) <= 89, SAT e=90 | step 1, (25,27)<=87 |
| 3 | ex(27,27) <= 91, SAT e=92 | step 2 |
| 4 | ex(26,28) <= 92, del: 93 edges, a column has degree <= 3 | step 2 |
| 5 | ex(26,29) <= 93, SAT e=94, at most one column of degree 2 | steps 2, 4, (25,29)<=91 |
| 6 | ex(26,30) <= 95, SAT e=96 | step 5, (25,30)<=93 |
| 7 | ex(27,28) <= 94, del: 95 edges, a column has degree <= 3 | step 3 |
| 8 | ex(28,28) <= 96, SAT e=97 | step 7 |
| 9 | ex(27,29) <= 96, del: 97 edges, a row has degree <= 3 | step 5 |
| 10 | ex(28,29) <= 98, SAT e=99 | steps 8, 9 |
| 11 | ex(27,30) <= 98, del: 99 edges, a row has degree <= 3 | step 6 |
| 12 | ex(28,30) <= 100, SAT e=101 | steps 10, 11 |
| 13 | ex(29,30) <= 103, del: 104 edges, a row has degree <= 3 | step 12 |
| 14 | ex(28,31) <= 103, del: 104 edges, a column has degree <= 3 | step 12 |
| 15 | ex(29,31) <= 105, SAT e=106 | steps 13, 14 |
| 16 | ex(26,31) <= 98, del: 99 edges, a column has degree <= 3 | step 6 |
| 17 | ex(26,32) <= 100, SAT e=101 | step 16, (25,32)<=98 |
| 18 | ex(27,32) <= 103, del: 104 edges, a row has degree <= 3 | step 17 |
| 19 | ex(28,32) <= 105, SAT e=106 | steps 14, 18 |
| 20 | ex(29,32) <= 107, SAT e=108 | steps 15, 19 |

Targets: (26,27), (27,27), (26,29), (26,30), (29,32). Step 6, (26,30), is being run by thread g8-e, not here. The cells (27,31), (29,29), also in this share, are not needed by any target and were not run.
External inputs: (25,26)<=85, (25,27)<=87, (25,29)<=91, (25,30)<=93, (25,32)<=98.

## Why not one CNF per column type
g8-b's `encode_type.py` is sound, but the near-regular types did not finish: for eight of these jobs the most regular type was unsolved after
40 s (short trial). Here the case split is on the neighbourhood of a well-chosen column instead.

## Proof
Suppose a graph with sides M (rows), N (columns), girth >= 8 and >= E edges exists. Delete edges until exactly E remain.

**Lemma 0 (minimum degrees).** Deleting a column of degree r leaves E-r <= ex(M,N-1) edges, and similarly for rows. In every SAT job except step 5 this
makes all degrees >= 3. In step 5, columns have degree >= 94-92 = 2, and two columns of degree 2 would leave 90 > 89 edges on (26,27). So at most
one column has degree 2. Below, r2 and c2 (0 or 1) bound the number of rows and columns of degree 2.

Write k_c for the size of column c, d_a for the degree of row a, and w(c) = sum over rows a of c and columns c' != c through a of (k_{c'}-1).

**Lemma 1 (balls are trees).** The k_c + w(c) rows within distance 3 of column c are distinct, so k_c + w(c) <= M. The same holds with rows and columns exchanged.
Hence k_c <= kc := floor((M+2*r2+c2)/5) and d_a <= kr := floor((N+2*c2+r2)/5).
*Proof.* Two different paths of length <= 3 from c to one row would give a cycle of length <= 6. Each row of c has at least two further columns, each with
at least two further rows, so w(c) >= 4k_c, except that one row of degree 2 loses at most 2 and one column of size 2 loses at most 1. QED

**Lemma 2 (sum of w).** sum_c w(c) = sum over edges (a,c) of (k_c-1)(d_a-1). *Proof.* Count triples (c,a,c') with c != c' both through a, weighted by k_{c'}-1. QED

**Lemma 3 (root).** Let the root be a column with w maximal and, among those, of smallest size. Put k0 = its size and w0 = w(root). Every other column c has
w(c) <= w0 if k_c >= k0, and w(c) <= w0-1 if k_c < k0. By Lemma 1 the root, its rows, the further columns through them ("children") and
their further rows ("leaves") form a tree. The *shape* lists, for each root row, the sizes of its children. `shapes()` enumerates all shapes
within the limits kc, kr, M, N, r2, c2, with children sorted within a root row and root rows sorted. The sizes of the other ("free") columns form a non-increasing
sequence with sum E minus the edges at the root and children. `size_types` enumerates all of these. So (shape, sizes) is always listed, unless
Lemma 4 excludes it.

**Lemma 4 (necessary conditions).**
(a) A child of size k on root row i has w = (k0-1) + sum of (k'-1) over its siblings + contributions of its k-1 leaves. Each leaf contributes >= 4, with total loss at most
2*r2+c2. This must respect Lemma 1 and the cap of Lemma 3.
(b) The columns within distance 3 of root row i are its own columns, the children of the other root rows, and at least 2 further columns for each of its leaves
(one leaf may have only 1 if r2 = 1). They are distinct, so their number is at most N.
(c) (Uses kc, kr >= 3, true in every job.) sum_c w(c) <= w0 + sum over the other columns of min(M-k_c, cap). For the left side use Lemma 2. Edges at root rows are known exactly. For any other edge put K = k_c-1, D = d_a-1. Then
KD >= 2K+2D-4 when K,D >= 2, or when K = D = 1. With D = 1 < K the bound is too high by K-2 <= kc-3, and with K = 1 < D by D-2 <= kr-3. Each such row or column has two
edges. Summed over the other rows, 2K+2D-4 needs only the known column sizes and sum d(d-1), which is at least its value for equal-as-possible degrees. QED

**Lemma 5 (ordering).** Label the root 0, its rows first, children in shape order, then the leaves child by child, then the remaining rows; free columns come last, by size. Among all
labellings consistent with the case, take one for which the free part (all rows x free columns, read row by row) is lexicographically largest. Each of these swaps gives another
consistent labelling: two rows with the same parent column; two rows outside the ball; two free columns of equal size; two equal-sized children of one root row together with their
leaves; two root rows with equal child sizes together with their children and leaves. None of them can make the free part larger. For adjacent blocks of rows this says that the first
block, read row by row, is >=lex the second. For adjacent columns it says the first is >=lex the second (look at the first row where they differ). So all ordering clauses hold at once. QED

**Lemma 6 (sub-cases, used only for cases that do not finish as a whole).** In the labelling of Lemma 5, look at the free part of the first leaf row (the first row of the free part that is not
all 0, since root rows meet no free column). Within a class of free columns of equal size, the ones of this row come first, because the first non-zero row
decides the order of the columns. So the row is given by its number of ones in each class. Their sum is d-1, where d is the row's degree, so it lies between 2 (1 if a row of
degree 2 is still allowed) and kr-1. `split_rows` lists all such count vectors. Each gives one CNF with this row fixed. QED

The CNF (`encode_root.py`) states: girth >= 8 (the encoding of g8-b's `encode_type.py`), the fixed tree, the free column sizes, the row degree limits, two sets of
counting constraints, and Lemma 5. The counting constraints are:
- for each column c other than the root, sum of (k_j-1) over the columns j sharing a row with c is at most min(M-k_c, cap). Two columns share at most one row, so
  the sum is w(c), and this is Lemma 1 with the cap of Lemma 3;
- for each row a, d_a + sum of (d_b-1) over the rows b sharing a column with a is at most N. This is Lemma 1 with sides exchanged.

Their auxiliary variables ("c and j share a row", "d_b >= t", and copies used as weights) are only forced true, never false. Setting each to its true value satisfies all
clauses, so no graph is lost. The idea of stating these counts directly is g8-b's (`encode_loc.py`); the caps are ours. So if the graph exists, one listed CNF is satisfiable.

## Files
- `shapes.py M N E r2 c2` lists the cases. `encode_root.py` writes one CNF. `run_root.py` refutes all cases of a job (proof hashed and checked by `cake_lpr`).
- `cases_M_N_E.csv`: one line per case with CNF hash, proof hash, proof size, verdict and seconds. A filled `counts` column marks a sub-case of Lemma 6; such a case counts only if all its sub-cases are there.
- `certified.csv`: one row per finished SAT cell with an `assumes` column; `cnf_sha` is the sha256 of its ledger. The chain table above records the dependencies.
- `REFEREE.md`, `referee/`: the separate review and its scripts.
- `validate.py`, `validation_log.txt`: tests. `encode_type.py` is an unchanged copy from g8-b, used by the tests.
