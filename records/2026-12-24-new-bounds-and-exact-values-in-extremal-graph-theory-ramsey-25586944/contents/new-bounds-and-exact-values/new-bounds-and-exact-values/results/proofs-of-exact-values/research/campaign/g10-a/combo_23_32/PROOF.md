# Proof: ex(23,32) <= 75 for girth >= 10, given smaller cells

Refereed: `../REFEREE3.md` (all steps except the results of the cubes in step 5, which were still running then, and the splitting of three cubes, which is newer).

Suppose G is bipartite with sides R (23 rows) and C (32 columns), girth >= 10 and 76 edges (delete edges if there are more).

**Inputs.** The older certified ledgers, the star bound of `../../../results/elementary-bounds/`, and the cells named in `roots_840.json` -> key[1], as recorded by g10-theory's imp_23_32/ (19 of them affect a
bound used here; list in `../REFEREE3.md`). (23,31) <= 74 is an assumption there; it is proved in `../chain23/` and in g10-theory's cells/23_31.json. (22,32) <= 74 and (23,30) <= 73 are used by one deletion step
from (22,31) <= 72 and (23,29) <= 71. No input is (23,32) or depends on it. (23,30) <= 72 is not used.

**Step 1 (configurations).** g10-theory (README sections 1-3) lists all possible *configurations* of a row: its row type (the degrees of its columns) with the types of its columns, where the type of a column is
the multiset of the row types on it. There are 13459. Let D be the 840 configurations of `roots_840.json`. For each, a CNF saying "some row of G has this configuration" is refuted by `cake_lpr`. Its clauses may use that
every row has a configuration in the live set left by the first `after` entries, so an entry relies only on earlier entries. *Live* means: not in D, and closed under support (if a column type q occurs at a row,
every row type on q must have a live configuration containing q). By g10-theory's Lemma 3 every row of G has a live configuration, and every column a type occurring in one. There are 701 live configurations.

**Step 2 (cases).** For a row v let p(v) = sum over its columns of (degree - 1); its row type determines it. In every live configuration all columns have size 2 or 3 and p is 4, 5 or 6. So G has twelve columns
of size 3 and twenty of size 2 (32 columns, 76 edges). Counting pairs (row, column on it), sum p(v) = 20*2*1 + 12*3*2 = 112. With 23 rows, the numbers of rows with p = 4, 5, 6 are (a, 26-2a, a-3), a = 3,...,13.

**Step 3 (equations for a case).** Fix a case: c_2 = 20, c_3 = 12, and n_p rows with p(v) = p. Configurations using a p-value with n_p = 0 may be deleted and support closure applied again.
Let y_f be the number of rows with configuration f, x_q the number of columns of type q. Then y, x >= 0 and
(a) sum of y_f over f with p-value p equals n_p; (b) sum of x_q over q of size k equals c_k;
(c) for every q and every row type t on q: sum_f y_f mult_f(q) [type of f = t] = mult_q(t) x_q. Both sides count the incidences between columns of type q and rows of type t.

A certificate consists of integers a_p, b_k, d(t,q) with
  a_{p(f)} + sum_q mult_f(q) d(type(f),q) <= 0 for every live f,   b_{|q|} - sum_t mult_q(t) d(t,q) <= 0 for every live q,   V = sum a_p n_p + sum b_k c_k > 0.
Multiply (a), (b), (c) by a, b, d and add: V = sum_f y_f (first expression) + sum_q x_q (second expression) <= 0, a contradiction.
`certs.json` has such certificates for a = 8,...,12, and for a = 13 no configuration is left. So a = 3,...,7 remain.

**Step 4 (exact row types).** In these 5 cases let n_t be the number of rows of type t, for the 8 row types with a live configuration. With (a) replaced by
(a') sum of y_f over f of type t equals n_t, the same computation shows: if (a_t, b_k, d) satisfies the inequalities on all live f and q, then every vector n with
sum a_t n_t + 20 b_2 + 12 b_3 > 0 is impossible. The inequalities do not mention n, so one certificate serves for many n. The possible n are the non-negative integer vectors
with the right number of rows for each p, sum n_t (number of 2s in t) = 40 and sum n_t (number of 3s in t) = 36. There are 1377. The 15 certificates of `typecerts.json` exclude 1258. 119 remain (`list119.csv`).

**Step 5 (cubes).** Each of the 119 is an exact-type cube of `../README.md` Lemma 5 (encoder `../henc.py`), refuted with `cake_lpr`: `runs119_a.csv`, `runs119_b.csv`. Cubes 6, 9 and 12 were also split (`sub119.py`, `sub.csv`):
a subcube adds unit clauses that fix all entries of the first two size-3 columns, and a cover CNF (the cube plus the negation of every subcube) is refuted as well, so the subcubes are exhaustive whatever the reason for choosing them.
STATUS: see `README.md`.

**Conclusion.** All 119 are refuted (`check_output.txt`), so G does not exist and ex(23,32) <= 75. Then ex(23,33) <= 77: 78 edges on 33 columns has a column of degree <= 2, and deleting it leaves >= 76 edges on (23,32).

**Checkers.** `check.py G10THEORY_DIR` rebuilds the configurations with g10-theory's `shard.setup` (ce63301), and with its own code does the support closure, all inequalities, the enumeration of step 4 and the
comparison with the verified cubes. `check119.py WORK` regenerates the CNF hash of every cube. Neither re-verifies the 840 refutations.

## Appendix: a second derivation of the case list
Every column has degree >= 76 - ex(23,31) >= 2. By `../README.md` Lemmas 1-4 and `../PLEVEL.md` Lemma 6, (column sizes, number of rows with each p) is one of 127 cases; the covers are in `../runs_23_32.csv`. 107 of them are refuted by
coarse cubes there, with inputs (22,29) <= 69, (22,31) <= 72, (23,31) <= 74. The 20 others are the 11 cases of step 2 and 9 more (a column of size 4, or a row with p = 7), which `certs.json` excludes too: 14 certificates and one case without live configurations in all. The main proof does not use this.
