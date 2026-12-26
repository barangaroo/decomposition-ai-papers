# Thread g8-d: ex(m,n;{C4,C6}) for (17,18), (17,19), (18,18), (20,20) and aux rows

"Graph" means a bipartite graph with m rows, n columns and girth >= 8. ex(m,n) is its maximum edge
count, and U(m,n) is a proved upper bound. Lower bounds are the graphs in
`research/results/bipartite-girth8-rect/certs/`, re-checked by `check.py`.

Only three cells need SAT: **(16,16), (17,18), (20,20)**. Every other cell follows from these and
the older ledger by the two lemmas D and M. Nothing here uses Afzaly-McKay.

## Lemmas
**Lemma D (deletion).** Let G have e edges. A column of minimum degree has degree <= floor(e/n), so
e - floor(e/n) <= U(m,n-1). Also, every column has degree >= e - U(m,n-1). The same holds for rows
with U(m-1,n). *Proof:* delete the column; the rest is an m x (n-1) graph of girth >= 8.

**Lemma M (Moore count).** If all degrees are >= 3 and some row has degree D, then n >= 5D. If some
column has degree D, then m >= 5D.
*Proof.* Let the row be a. It has D neighbours. Each neighbour l has >= 2 further rows b, and each
such b has >= 2 columns other than l. All these columns, together with the neighbours of a, are
distinct: a coincidence would give two different paths of length <= 3 from a to one column, hence a
cycle of length <= 6. So n >= D + D*2*2 = 5D. Transpose for columns.

**Lemma T (tree deletion).** Let G have exactly E edges, and let T be a tree in G with s rows, t
columns and k = s+t <= 7 vertices. Then the degree sum over T is >= E + (k-1) - U(m-s,n-t).
*Proof.* G has no other edge between vertices of T: it would close a cycle of length <= k < 8. So
exactly (degree sum) - (k-1) edges meet T. The edges that remain form an (m-s) x (n-t) graph.

**Lemma E (C6 clauses).** Given that two rows share at most one column, the clauses
c[a,b,j] & p[b,d] & p[a,d] -> x[d,j] hold exactly when there is no C6.
*Proof.* If G has girth >= 8 and rows a,b,d pairwise share columns j (for a,b), k (b,d), l (a,d),
then j,k,l are not all distinct (else a 6-cycle), and any equality puts all three rows on one column.
That column is the unique common column j of a,b, so x[d,j] holds. Conversely, a 6-cycle a-j-b-k-d-l
satisfies the premise, so x[d,j] would hold; then b and d share both j and k, a contradiction.

**Lemma S (symmetry breaking with a chosen root).** Let P be a property of a row that is invariant
under relabelling (here "degree = D" or "degree >= D"), and suppose some row of G has P. Then G is
isomorphic, sides preserved, to a matrix in which row 0 has P, rows 1..m-1 are lexicographically
non-increasing, and all columns are lexicographically non-increasing (row 0 most significant).
*Proof.* Move a row with P to position 0. Among all matrices reachable from this one by permuting
rows 1..m-1 and permuting columns, take the one whose row-major string is largest. If rows a < a'
(both >= 1) were out of order, swapping them would leave the rows before a unchanged and increase row
a. If columns j < j' were out of order, let r be the first row where they differ; swapping leaves rows
before r unchanged and increases row r. Either contradicts maximality. Row 0 keeps P because column
permutations preserve its degree.
All other options (degree bounds, trees, edge count) are invariant under these permutations.

**Transposition.** It is used only for (16,16), and only *before* a matrix is chosen: the hypotheses
of the case are symmetric in rows and columns, so G may be replaced by its transpose, and then Lemma S
is applied to the graph obtained. No clause compares the matrix with its transpose, so there is no
interaction with the lex ordering.

If a graph with more than E edges exists, deleting edges gives one with exactly E. So E = ex+1 exactly
is the only case to refute.

## Bounds taken from older ledgers (cake_lpr verified)
U(12,14)=36, U(13,14)=38, U(13,15)=39, U(15,16)=46 (`bipartite-girth8-rect/certified_upper_{readoff,derived}.csv`).
By Lemma D (arithmetic in `check.py`): U(14,14)=40 from (13,14); U(14,15)=42 from (13,15);
U(14,16)=44 from (14,15); U(14,17)=46 from (14,16); U(15,15)=45 from (14,15); U(15,17)=48 from (15,16).

## The chain
1. **(16,16) <= 47, SAT.** Suppose 48 edges. Degrees are >= 48-U(15,16) = 2. Lemma T gives degree sums
   (2,1),(1,2): >= 50-42 = 8; (2,2): >= 51-40 = 11; (3,1),(1,3): >= 51-39 = 12.
   If all degrees are >= 3, that is case `16_16_reg`. Otherwise some row or column has degree 2, so some
   row or column has degree >= 4; transposing, a row does. The maximum row degree is 4 (`16_16_D4`) or
   some row has degree >= 5 (`16_16_D5up`).
2. **(16,17) <= 49.** With 50 edges some column has degree <= 2, leaving 48 > U(16,16).
3. **(16,18) <= 51.** With 52 edges some column has degree <= 2, leaving 50 > U(16,17).
4. **(17,17) <= 51.** With 52 edges all degrees are >= 52-49 = 3, and some row has degree >= 4. Lemma M: 17 >= 20, false.
5. **(17,18) <= 52, SAT.** Suppose 53 edges. Rows have degree >= 53-U(16,18) = 2, columns >= 53-U(17,17) = 2.
   *Proof used:* every column has degree in [2,17], and the degrees sum to 53, so the sorted column degrees are one of 295
   sequences. Each is refuted by its own CNF with exact column degrees and row degrees >= 2 (`types_17_18_53.csv`).
   The method and the two scripts `encode_type.py`, `run_types.py` are thread g8-b's, copied unchanged from
   `claude/exact-g8-b` (9b0ab4d); the encoder docstring proves its symmetry breaking sound. The tree bounds are not used.
   *Second route, partial:* Lemma T: (1,1) >= 54-49 = 5; (2,1) >= 55-48 = 7; (1,2) >= 55-47 = 8; (2,2) >= 56-46 = 10;
   (3,1) >= 56-46 = 10; (1,3) >= 56-U(15,16) = 10, using U(16,15) = U(15,16).
   53 > 3*17, so some row has degree >= 4 and the maximum row degree is 4, 5 or >= 6. If it is 4,
   the minimum row degree is >= 3 (`17_18_D4_r3`) or exactly 2 (`17_18_D4_r2`, rooted at a degree-2 row). Only `17_18_D4_r3` and
   `17_18_D6up` finished; `17_18_D4_r2`, `17_18_D5` and the undivided `17_18_D4`, `17_18_D5up` were stopped by hand and prove nothing.
6. **(17,19) <= 54.** With 55 edges some column has degree <= 2, leaving 53 > U(17,18).
7. **(17,20) <= 56.** With 57 edges some column has degree <= 2, leaving 55 > U(17,19).
8. **(18,18) <= 54.** With 55 edges all degrees are >= 55-52 = 3, and some row has degree >= 4. Lemma M: 18 >= 20, false.
9. **(18,19) <= 56.** With 57 edges: columns >= 57-U(18,18) = 3, rows >= 57-U(17,19) = 3, and some row has
   degree >= 4 (57 > 54). Lemma M: 19 >= 20, false.
10. **(18,20) <= 58.** With 59 edges some column has degree <= 2, leaving 57 > U(18,19).
11. **(19,19) <= 58.** With 59 edges all degrees are >= 59-56 = 3, and some row has degree >= 4. Lemma M: 19 >= 20, false.
12. **(19,20) <= 60.** With 61 edges: columns >= 61-U(19,19) = 3, rows >= 61-U(18,20) = 3, and some *column* has
    degree >= 4 (61 > 60). Lemma M: m = 19 >= 20, false.
13. **(20,20) <= 62, SAT.** With 63 edges all degrees are >= 63-U(19,20) = 3. Lemma M: no degree is >= 5
    (that needs 25). Some row has degree 4 (63 > 60): case `20_20`.

## SAT cases
`cases.csv` holds each case: CNF and proof sha256, proof size, `cake_lpr` verdict and encoder arguments.
CNF: `encode_root.py m n edges out.cnf <encode_args>`. Solver: `cadical --unsat --lrat --binary=false`,
streamed through a hash into `cake_lpr` by `run.py`.

## Files
- `encode_root.py`: encoder. `cases.json`, `run.py`: cases and driver.
- `validate.py`: (a) 1500 random option sets on all cells up to 4x5 against brute force over all girth-8
  matrices; (b) planted test on published witnesses. Log: `validation.txt`.
- `encode_type.py`, `run_types.py`, `types_*.csv`: per-type encoder, driver and ledgers.
- `check.py`: recomputes the chain and the 295-type cover from the older ledgers, regenerates every CNF hash, and re-checks the
  witness graphs. Writes `certified.csv` and `deps.csv`.

## Cross-check
The hand-proved steps 8, 9, 11, 12 and the SAT step 13 were also run by column types (`types_18_18_55.csv` etc., with minimum
degree 3 on both sides). These are redundant: no value rests on them.

## Status
All 13 cells are certified: (16,16)=47, (16,17)=49, (16,18)=51, (17,17)=51, (17,18)=52, (17,19)=54, (17,20)=56,
(18,18)=54, (18,19)=56, (18,20)=58, (19,19)=58, (19,20)=60, (20,20)=62. `python3 check.py` re-derives everything except the
LRAT proofs, which were streamed and not stored. Referee: see `REFEREE.md`.
