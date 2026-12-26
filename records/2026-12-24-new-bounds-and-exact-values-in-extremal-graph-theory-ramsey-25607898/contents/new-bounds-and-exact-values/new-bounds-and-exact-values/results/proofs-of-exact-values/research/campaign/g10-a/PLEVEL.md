# Two-level cubes for the m = 22, 23 block (`pcubes.py`, `penc.py`, `certify2.py`)

Notation and Lemmas 1-5 are those of README.md. Here the row types are not fixed at first.

**Lemma 6 (only the p-degrees matter globally).** Fix a profile and let W = sum_j |j|(|j|-1), Q = sum_j |j|(|j|-1)^2 over all n
columns. Then sum_v p(v) = W and sum_v sq(v) = Q (count pairs row-column), so (global) of Lemma 3 reads
m + W + sum_v p(v)^2 - Q <= m^2. It depends only on the *p-distribution*, the number of rows with each value of p.

**Coarse cube.** For each profile and each p-distribution with values from the allowed types (Lemmas 2 and 4), sum W and the
inequality of Lemma 6, there is one CNF (`penc.py`). Rows are numbered by increasing p. Variables and C4/C6/C8 clauses are those of
Lemma 5. The other constraints are:
- column sizes are exact, there are n - #big pairs in g, and every row has exactly its p-degree;
- the vector (b_1, b_2, ...) of every row is one of the allowed types with that p. The number s need not be fixed: s = p - sum_i b_i(d_i - 1);
- (local) of Lemma 3. Since s = p - sum b(d-1), sq(v) = p(v) + sum over big j containing v of (|j|-1)(|j|-2). So (local) is
  sum_u P[v,u](1+p(u)) - sum_i B[v][i](d_i-1)(d_i-2) <= m - 1 + p(v). It is linear, and is written with the literals -B[v][i];
- symmetry breaking as in Lemma 5, for rows of equal p instead of equal type. The constraints are invariant under permuting such rows
  and big columns of equal size, and the argument of Lemma 5 applies unchanged with the whole row of B.

**Splitting.** A coarse cube that reaches its time limit is replaced by all type distributions with that p-distribution, each solved as a
cube of Lemma 5 (`henc.py`, already refereed).

**Covers (all refuted with `cake_lpr`).** *profile cover*: as in README.md. *p-cover*: m rows with p-values of allowed types, sum W and
sum p^2 <= m^2 - m - W + Q, equal to none of the listed p-distributions. *type cover*: m rows with allowed types, the given number of rows for each p,
and the totals of Lemma 5, equal to none of the listed type distributions.

**Conditional rows.** Bounds that no ledger has verified yet are *assumed* at the table value. `assumes_m_n.csv` lists every bound used
and marks each assumed one `ASSUMED`. `minimal_assumptions` first drops every assumed value whose removal leaves the case list unchanged.
A row becomes unconditional only when all its assumed values are certified. Afzaly-McKay is never cited as proof.

## Status (2026-12-23)
Refereed by a separate agent: `REFEREE2.md`, PASS for every row below, each conditional on its outside inputs, which the referee did not check.

| claim | where | outside inputs |
|---|---|---|
| (22,33) <= 75 | `runs_22_33.csv` | (21,32) <= 72, (22,31) <= 72 |
| (23,30) <= 73 | `chain23/` | (22,27) <= 66, (22,29) <= 69 |
| (23,31) <= 74 | `chain23/` | (22,27) <= 66, (22,29) <= 69, (22,31) <= 72 |
| (23,29) <= 71 | `chain23/` | (22,25) <= 63, (22,27) <= 66, (22,29) <= 69, (23,28) <= 70 |
| (23,33) <= 77 | one-line deletion | (23,32) <= 75 |

- **(23,33):** 78 edges on 33 columns has a column of degree <= 2; deleting it leaves >= 76 edges on (23,32). So `runs_23_33.csv` adds nothing beyond (23,32) <= 75.
  In the same way the older `runs_23_31.csv` adds nothing beyond its assumption (23,30) <= 72. Use `chain23/` for (23,31).
- **(23,32) <= 75** is proved in `combo_23_32/` (given its inputs), not by the coarse cubes alone: 107 of 127 are verified in `runs_23_32.csv`.
- `minimal_assumptions` keeps the case list unchanged. It is sound but does not find a shortest list of assumptions.
- `certify2.py` resumes by job name and does not compare `cnf_sha`. After any change of the encoder, delete the ledger first. The referee regenerated all
  3910 CNF hashes of the refereed runs and all matched.
- The covers do not protect the type lists; those rest on Lemmas 2 and 4 and on the referee's own recount.
- `validation_plevel.txt`: one small-cell batch was cut at its time limit after 28 cells, with no mismatch.
- No row of this block is in `certified.csv`, because every one depends on another thread's results.
