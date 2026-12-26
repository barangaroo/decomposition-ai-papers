# Referee report: ex(18,23) <= 53 and ex(19,24) <= 56 (girth >= 10)

## Verdict
- **(18,23): PASS.** No bipartite graph with sides (18,23), girth >= 10 and 54 edges. With the witness, ex(18,23) = 53.
- **(19,24): PASS.** No bipartite graph with sides (19,24), girth >= 10 and 57 edges. With the witness, ex(19,24) = 56.

I found no error in the lemmas, the lists, the encoder or the proof runs. There are no failures and no mathematical gaps; the
documentation points are at the end. Two limits apply to this verdict:
- The reduction from graphs to CNFs is a written proof plus list-making code. I checked it by hand and by recomputation; it is not
  formally verified.
- The proof rests on the older ledger bounds, which I took as given (see "Not checked").

Referee scripts and result files are in `referee/`.

## 1. Lemmas and code, line by line: PASS
- **Lemma 1.** U(18,22) = 52 = 54-2 and U(19,23) = 55 = 57-2, so every column has size >= 2. The excess is 8 and 9. PASS.
- **Lemma 2.** The deleted row and t columns meet D + sum c_i - t edges: the only edges among these vertices are the t star edges, since
  the columns are all neighbours of the row. The code tests t = 0..D on the smallest columns, and skips a t with no available bound.
  A row of degree 0 or 1 is excluded by t = 0. PASS.
- **Lemma 3, local.** Two coinciding rows in the ball give a cycle of length 4, 6 or 8 in each case (same first column, different first
  columns, shared second column, return to v or to a distance-2 row). Column sizes play no role. PASS.
- **Lemma 3, global.** It is the sum of (local), with sum_v sum_{u~v} p(u) = sum_u p(u)^2. PASS.
- **Lemma 4.** Induction: if A contains all occurring types, then each row u on a column of size d has p(u) >= pmin(d), so a removed type
  does not occur. A is finite and shrinks. `pmin` is only used for column sizes the type lies on, so the 10^6 default never matters. PASS.
- **Lemma 5, symmetry.** Both groups act on one common vector, so one labelling satisfies all lex clauses together. For equal B-rows, the
  first changed entry of g is (c,a) with c < a, or else (a,c). In both cases c is the first outside index where the rows differ. PASS.
- **C6 and C8 clauses.** Sound. If ab, bc, cd, da use four different columns, there is an 8-cycle. If two of these columns agree, all four
  rows lie on one column. All three cyclic orders of each 4-set are present. PASS.
- **Cut p <= m-1.** Sound, because p(v) counts distinct other rows. The `break` is sound because p increases with s. PASS.
- **Repeated literals.** `Enc.card` was right on 105,596 (constraint, assignment) evaluations, including weighted literals. PASS.
- **Sizes and rows with no big column.** The profile is decreasing and `sizes` uses the same order in all files. For a row with no big column
  the B-part of the lex is empty and the g-part is unconditional, as it should be. PASS.
- **Cover CNFs.** The slot, sorting and tally clauses force exact values. Only the listed multisets are blocked, and each of them has a cube. PASS.

Empirical tests of the same points:
- **Lemma 2:** 16,019 instances on the certificate graphs (394 graph orientations), no violation.
- **Lemma 3:** the ball count is *exactly* the left side of (local) on those graphs and on 44,848 rows of 3,000 random girth >= 10 graphs
  with column sizes up to 24.
- **Exhaustive (`small.py`):** for 9 small profiles (m = 5..7, big sizes 3, 4, 5) and 70 type sequences, the CNF models equal the
  brute-force list of graphs, for their encoder with and without the ball constraint and for mine. With symmetry breaking on, every
  orbit is still hit.
- **Over-constraint (`controls.py`):** 209 graph orientations (all with m <= 26 and every column of degree >= 2) were relabelled to satisfy
  the ordering and fixed by unit clauses. Their full CNF (symmetry and ball on) was SAT 209/209, and so was mine.

## 2. Recomputation of lists and bounds: PASS
`recount.py` imports nothing from the thread and uses a different enumeration (forward DP, then backtracking).

| cell | profiles | distributions mine | distributions theirs | sets |
|---|---|---|---|---|
| (18,23), E = 54 | 22 | 56 | 56 | equal |
| (19,24), E = 57 | 30 | 1414 | 1414 | equal |

- `deps.csv`: all 31 lines (15 + 16) match the ledgers, and the keys are exactly the bounds my code needed.
- Derived bound: ex(11,18) <= 34 follows from ex(11,17) <= 33, since 34-1 = 33 is allowed and 35-1 = 34 is not.
- ex(18,23) <= 53 is used only for (19,24).
- No circularity (`ledgerdag.py`): the 111 ledger rows cite only rows with smaller m+n, with matching values. The cells rest on 80 and 88
  ledger rows, none of which is (18,23) or (19,24).

## 3. Independent encoder: PASS
`refenc.py` does not import `henc.py` or pysat. It replaces the C6 and C8 clauses by "each pair of rows has at most one path of length
<= 4", and uses its own counters. These are plain solver verdicts without checked proofs.

| cell | symmetry breaking | ball constraint | cubes UNSAT | note |
|---|---|---|---|---|
| (18,23) | none | yes | **56 / 56** | slowest 222 s |
| (18,23) | yes | none | 53 of 56 tried | 40 s limit (one of the 53 took 131 s in a run with a longer limit); 3 timed out |
| (18,23) | none | none | 2 of 8 tried | 60 s limit; the other 6 timed out |
| (19,24) | yes (own code) | yes | **1414 / 1414** | 4 did not finish with my first row order and took 2-13 s with another |
| (19,24) | none | yes | 157 of 160 tried (random order) | 120 s limit; 3 timed out |
| (19,24) | yes | none | 92 of 100 tried (random) | 40 s limit; 8 timed out |

No cube was SAT in any run. Every timeout above was decided UNSAT in another row of the table.

SAT controls, solved freely (graph not given), with the graph's own profile and distribution: (17,23) with 52 edges, (18,22) with 52,
(18,23) with 53 and (19,24) with 56. All four are SAT in their encoder (symmetry and ball on) and in mine (both off).

## 4. Regenerated CNFs and proofs: PASS
- **All 1524 CNFs** (79 + 1445) were regenerated with their code: every `cnf_sha` matches.
- **All 1524** were solved again with cadical and checked with `cake_lpr`: 1524 times `s VERIFIED UNSAT`, and all 1524 proof hashes match.
  By kind: 2 profile covers, 52 distribution covers, 1470 cubes.
- The manifest `cnf_sha`, the `proof_sha` and the total proof bytes in `certified.csv` match for both cells.
- The csv line counts equal the job lists (79 and 1445), in the same order, with every verdict `s VERIFIED UNSAT`.
- The three binaries match `SHA256SUMS`.

## 5. Lower-bound witnesses: PASS
Own graph6 reader and own girth routine, compared with networkx.

| file | sides | edges | girth |
|---|---|---|---|
| `b468_m18_n23_e53.g6` | 18, 23 | 53 | 10 |
| `b468_m19_n24_e56.g6` | 19, 24 | 56 | 10 |

## Documentation points (none affects the result)
1. The README's trusted base should also name `rowtypes.py`, `cover.py` and the older ledger bounds.
2. In `deps.csv`, ex(18;23) <= 53 is marked `certified` without saying that it comes from this thread's own `certified.csv`.
3. Rerunning `certify.py` appends duplicate rows to `certified.csv` and `deps.csv`.

## Not checked
- The older ledger rows themselves: I compared values and dependencies, but did not regenerate their CNFs or proofs.
- The correctness of `cake_lpr`.
- My own encoder's UNSAT answers have no checked proofs.
- `validate.py` and `positive.py` were read but not rerun.
