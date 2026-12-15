# Referee report on the first version of this replay (arXiv:2611.34855v1, equiangular lines in dimensions 18–20)

- **Date:** 2026-11-28. Referee pass by AI agents (one lead and three separately briefed auditors, one per dimension), instructed to refute the work; a different model family from the agents that wrote the first version.
- **Reviewed:** the first version of this package (`independent/d18`, `d19`, `d20`, `shared/LEMMAS.md`, its report and its saved logs), against the paper text and the authors' repository at commit `9277bb1`.
- **Verdict on the first version:** the mathematics it checked is right and no error in the paper was found, but the report claimed more than the scripts did. "Independent re-verification … is complete" and "d = 18 PASS" were not true: for dimension 18 the root stage (Theorem 2.4) had no independent check and two of the four exceptional lattices were never finished. Three runners accepted saved pass flags instead of recomputing.
- **After the fixes below:** fit to publish as a *partial* replay with the scope stated exactly. It does not independently establish `N(18) ≤ 57` or `N(19) ≤ 72`.

## What holds

1. **The paper and the claims about it.** arXiv:2611.34855v1 exists with the stated title, authors (Djaljapayan, Liao, Yu) and date (looked up, not recalled); the abstract says "In collaboration with OpenAI's GPT-6". No v2 and no other published replay found by web search on 2026-11-28.
2. **Authors' replay.** Re-run by the referee: `combined-reproduction/replay.py` exits 0, all three dimensions pass, PASS lines identical to the saved log; `upstream/` tree unmodified.
3. **Shared lemmas.** `shared/LEMMAS.md` (Lemmas 1.2, 1.3, 2.2) re-derived by the referee; correct.
4. **Dimension 20.** Every finite computation the upper bound uses is recomputed exhaustively in exact arithmetic, with no read from `upstream/`. The `d_3(C) ≥ 186` case split is a proof (655,776 lines of minimum words, minimum weight sum 744 > 740; no 4-frame).
5. **Dimension 19, Stage A.** Every row family, cap and filter of the first version's relaxation is a necessary condition under the paper's lemmas (matched one by one to Sections 3.3–3.4). A full recompute by the referee gives 6,705 of 6,705 types excluded, identical to the saved outputs.
6. **Dimension 18, Stages B and C.** `niemeier.py` and `stagec.py` are sound; choice counts and bounds equal the paper's Table 2 for all 18 ordinary types; for the records the first version ran, the numbers equal the authors' own outputs.
7. **The first version's one finding about the paper is real.** See "Observations on the manuscript".

## What was wrong (and is now fixed)

| # | Defect in the first version | Fix (2026-11-28) |
|---|---|---|
| 1 | d18: Stage C for `A3^8` (5,504 surviving marks) and `A2^12` (20,724) never completed; report said "PASS (completed checks)" | `orbits.py`: marks grouped into classes under verified lattice isometries; one representative per class tested; hard assertion that every surviving mark is covered. 15 representatives, 472,704 plane tests, none passing, as in the paper's Tables 3 and 4 |
| 2 | d18: `run_all.py` read `excluded` flags from JSON files produced by an earlier version of `niemeier.py` than the one on disk | runner recomputes all 22 types and all Stage C records live and asserts the paper's numbers |
| 3 | d18: `stagec.py` counted a record as excluded when `k = 1` without testing it (not triggered: all records have `d` = 20 or 21) | single-normal test implemented; `k < 1` raises |
| 4 | d18: `audit_arith.py` contained three tautologies and a dead line; RESULT said it verified "all Prop. 2.8 inequalities" | removed; docstring states what it covers |
| 5 | d19: "Farkas certificates in `out/`" were verdict flags (`ok`, row names); no multipliers stored; `run_all.py` accepted fabricated `{"ok": true}` lines; the live spot-check could not fail | certificates with exact multipliers and tangent parameters stored; standard-library verifier rebuilds every row and checks every certificate; 6,705 of 6,705 types verified (20,561 Farkas certificates, 492 zero-column types) |
| 6 | d19: header said "nothing here is taken from the authors' verifier code", but the grouped one-label row was adopted after reading `root19_mixed_deficit.py` | header corrected; the row is justified from Lemma 3.7 |
| 7 | d19: `data/` holds the authors' certificate files; the upstream repository has no open licence | scripts read them from an upstream checkout with SHA-256 checks; `data/` is left out of the public package |
| 8 | d20: Table 12 printed, not asserted; one entry 75 against the paper's 65 explained as "early exit" (wrong reason) | 14 entries asserted equal; the fifteenth shown to depend on the order of deletions, which the text does not fix (both ≤ 90) |
| 9 | d20: Table 13 sampled (3 random `g` per weight) but reported as re-checked | all `2^23` lifts evaluated |
| 10 | d20: product bound 8 hard-coded from the paper's prose although the `A3^8` pattern (64,32) does not close without it | bounds 5 and 8 computed by exhaustive clique search and asserted |
| 11 | d20: one vacuous assert (`… or True`), Table 11 comparison print-only | real assertions |
| 12 | Report: "node v24.19.0" (the `node` first on PATH is v22.22.2); "117.48 s" with no stored transcript | versions and runtimes in the corrected report come from stored logs |
| 13 | the lab's status line said "verified (independent replay done)" and "d=20 100% re-checked" | status line corrected to the exact scope |

## Observations on the manuscript (for the authors)

1. **Section 3.3 / 3.3.1 / 3.4.1(2), one-label rule.** The text states the consequence of Lemma 3.7 only for a class against itself ("can each appear in at most one label per component"; "one-label-per-slot"). The authors' verifier groups all nonsingleton `A_d` slots (`k ≥ 2`) of a component type into one row (`root19_mixed_deficit.py`, group key at line 29, row at line 143). The grouped row is valid: by Lemma 3.7 two labels on one `A_d` component with sizes `k, l ≥ 2` have pairing width `2·min(k, l, d+1−k, d+1−l) ≥ 4`. With per-slot rows in its place, the relaxation is feasible (float LP) for `A8+A9`, `A1+A7+A9` and `A1^3+A5^3`; with the grouped row all 6,705 types are excluded. One sentence after Lemma 3.7 closes this. It is an omission in the text, not an error.
2. **Table 13.** Two cells list a weight that does not occur: `(8,3,0)` lists 128 (observed: 112 and 144) and `(11,3,1)` lists 112 (observed: 128 and 144). The paper says its rules "may overcount the possibilities", so this is within its stated allowance and does not affect the bound.
3. **Table 12, pattern `(24, 6^5)`.** The listed 65 is reached under one order of the paper's deletion rules and 75 under another; the text does not fix the order. Both are ≤ 90.

## Not checked by anyone here

- **Theorem 2.4** (Sections 2.2–2.4, no dual unit vector in dimension 18): roughly three quarters of Section 2 by length. Authors' replay only.
- **Section 3.6.2–3.6.3** shell and clique enumerations (`A3^8` 29 orbits, `A2^12` 81 computed orbits, the 20 other types): authors' replay only.
- Prose arguments (Section 3.6.1, the seven analytic `A2^12` cases, Section 4.4, Lemma 4.10, and others) were read by AI agents and re-derived in places; none is machine-checked.
- Section 5 (fixed-angle bounds) was not examined.
- The literature constants in `B(d)` (28, 40, 48, 59), the Niemeier classification and the transitivity of `Co_0` on norm-6 Leech vectors are cited, not re-proved.
- Our re-implementations follow the paper's algorithms. They are independent of the authors' code, not of the paper's mathematics; for d19 Stage A the model equals the authors' row for row, so a modelling error shared with the paper would not be caught.

## Where the evidence is

The referee's own probe scripts were not kept; the reproducible parts were folded into `independent/` and are exercised by the three `run_all.py` runners. The runs below are in `logs/`. Final referee runs (Apple M5 Max): d18 exit 0, 122 PASS / 0 FAIL, 442 s (6 workers); d20 exit 0, 123 s; d19 exit 0, 25 s (verify) and 65 s (`--regen`, certificate files byte-identical). The d19 fix was built and tested by its auditor in scratch and installed by the lead referee after the lab owner approved it.

---

# Addendum (2026-11-29): audit of the version 2 additions

- **What was audited:** the scripts added for version 2: `independent/d19/sec36.py`, `sec36_run.py`, `sec36_verify.py` (Sections 3.6.2–3.6.3) and `independent/d18/thm24_tables.py`, `thm24_codes.py`, `thm24_sieve.py`, `thm24_sieve_verify.py` with `certs_thm24/` (part of Theorem 2.4).
- **By whom:** two AI referee agents, one per dimension, each briefed separately with the code and the paper text and instructed to refute the work. They did not read the authors' repository. They worked on scratch copies and changed no file of the package. Each wrote its own test programs.
- **Verdict of both:** no blocking defect; nine items to fix (five for dimension 19, four for dimension 18) and a list of notes. All nine were fixed afterwards by the agent that wrote the scripts. **The fixes were re-run (logs in `logs/`) but not re-audited.**

## What held

Dimension 19 (Sections 3.6.2–3.6.3):

1. Every bound in `sec36.py` is a valid consequence of the paper's text (Lemma 3.4, Lemma 3.8, the Weyl normalisation, formula (25)); the cone test is an exact test of the nonzero simplicial cone; the orbit reduction of the markings is sound and every isometry is verified before use.
2. Every reference number typed into the scripts equals the paper's (Tables 9 and 10, the two flagged cases, the analytic shape, the matrices `H_4` and `P_3`, the constant 14).
3. The clique routine agreed with two brute-force routines of the referee on 40,300 random and structured graphs.
4. The referee's own recomputation of Section 3.6.3 (different code for orbits, product cells, cones and cliques) agreed with `sec36.py` on all 5,739 first-pass rows and all 542 second-pass sections of the twenty types.
5. The referee re-derived the paper's analytic argument for the `A2^12` shape and found that it uses only the shape of `w`, the position of the mark, the code weights 6, 9, 12 and Lemma 3.8, so it covers all 1,584 records of that shape.
6. Of 24 single-line corruptions with a result, the runner exited nonzero for 20; two of the other four were equivalent mutants, one was caught only by the separate verifier, and one was caught by nothing (item S1 below).

Dimension 18 (Theorem 2.4, the covered parts):

1. The four conditions used by `thm24_sieve_verify.py` and its symmetry step are correct consequences of Lemmas 2.5 and 2.6, inequality (4) and Sections 2.2.1, 2.4.2, 2.4.4, and the code implements them.
2. Independent checks by the referee, all with zero disagreements: the component table against Cartan matrices (36 components); the single-label and pair tests against a brute-force box of coefficients (10,279 labels, 4,606 pair tests); the evenness test against explicit weight vectors (36,520 cases); the stored cuts transported to every member of the removed orbits (995 cuts, 25,034 orbit members).
3. Tampering with the certificate files (deleted, duplicated, truncated or renamed records; empty, zero or negated cuts; bogus cuts on surviving types) made the verifier exit nonzero in every case.
4. The nine Type II codes are certified on all words; the four tests of Section 2.4.5 are valid necessary conditions in the paper's order; every permutation is verified before use. The referee computed the exact clique number 18 for a `d6^4` component by a method of its own (for four of the 32 surviving pairs) and 54 lines for 150 random surviving pairs of `d4^6`.
5. Every typed constant in the four scripts equals the paper's, extracted from the text by a program.

## What was wrong, and what was changed

| # | Finding | Change |
|---|---|---|
| d19 S1 | The second pass of Section 3.6.3 had no independent check: an unsound corruption of the cone test restricted to `D4^6` changed 30 of 510 section bounds and neither the runner nor the verifier noticed | the referee's own recomputation is now in the package as `sec363_referee.py` and is step 8 of the runner: it recomputes every first-pass row and every second-pass section and requires equality |
| d19 S2 | `sec36_verify.py` exited 0 on an empty or truncated list of representatives and printed a coverage number it did not check | it now requires a non-empty list, counts the dominant `w` and the marking records itself (13,192 and 43,980) and requires the class sizes to add up to that count; its output says that the grouping into classes is not re-derived there (tightened in the second round, item 2) |
| d19 S3 | For six Table 10 entries the runner printed an explanation (a greedy colouring in the paper) that its condition did not establish | the paper's second-pass colouring rule is implemented; `A17E7` now gives the paper's 78; the other five are reported as not reproduced, without a stated cause (the second round, item 4, adds how the colouring orders were chosen and what is known about the five) |
| d19 S4 | The `A2^12` orbit rows of Table 9 (88, 81, 7) were not reproduced, and the message asserted that the paper's group is smaller | the runner now reports those rows as not reproduced and checks the record counts instead (42,396 computed, 1,584 of the analytic shape) (superseded in the second round, item 5) |
| d19 S5 | The product-cell count of a marked first pass was compared with the shell only for second-pass records | compared for every marked first pass |
| d18 S1 | One-line scope statements ("ranks 1–5 and 18, rank 17 except four types") claimed more than is computed: seven types are only reduced to the paper's terminal cases, and the eleven integral types depend on the paper's reduction to codes | scope stated by counts everywhere: 2,735 excluded by recomputation, 11 conditionally, 7 terminal, 4 open, 2,609 untouched |
| d18 S2 | In a failing run the verifier's summary counted failed types as excluded (the exit status was correct) | failed types are counted separately, the `E8` types are counted separately, and the frontier is not compared when any type fails |
| d18 S3 | `thm24_codes.py` called its terminal step an exact maximum clique; it is a sum of component bounds for one surviving pair | reworded; all 32 surviving pairs of `d6^4` are now treated |
| d18 S4 | The draft note said the audit had been done before it had finished, and called the certificate verifier an independent implementation | this addendum; the note and the verifier now say that search and verifier have no import in common but were written by the same agent |

Notes also acted on: the structure of the analytic `A2^12` class is now checked against the paper's description (one cell of 16 axes with clique number 4, fifteen cells of 18 axes with clique number 5); a stored cut naming an absent label is rejected; certificate numbers must be integers or strings; the rank-17 headline no longer contains the word PASS.

Notes left as they are: a malformed certificate file ends in a Python traceback (nonzero exit) and not in a FAIL line; the 32,900 rank-17 cuts include cuts on zero-height labels that the verdict does not need; the classes of Section 3.6.2 (29 for `A3^8`) and the `d4^6` table row depend on a seeded random search for automorphisms, which can fail on another Python version but cannot pass wrongly; regenerating the certificates uses a floating-point search that may miss a cut on another machine, in which case the verifier fails.

## What the note may and may not say (from the two reports)

- It may not say that Theorem 3.2 or Theorem 2.4 is verified. Section 3.6.1, the 1,584 analytic `A2^12` records, the terminal root types and every lemma rest on the paper's written arguments.
- It may not say that the dimension-19 result is free of literature input: the Lemma 3.4 deletions use the published bound of 59 lines in dimension 18 and are needed for 30,228 `A2^12` records and 112 `A3^8` records. The paper's written argument for the 1,584 analytic `A2^12` records also needs the published bound of 48 lines in dimension 17 (Lemma 3.4 with `s = 2`: 73 − 48 = 25; the trace bound alone gives 51, hence 22). *(Second sentence added in the second round, item 1.)*
- It may not say that five of the Table 10 bounds are reproduced, or that the `A17E7` entry was predicted. For Table 9 it may say that the `A2^12` orbit rows are reproduced under a group of order 1,320 that the text does not name; it may not say that this is the paper's group. *(Changed in the second round, items 4 and 5. Before it this line read: "It may not say that Table 9 is reproduced for `A2^12` beyond the record count, or that five of the Table 10 bounds are reproduced.")*
- It may not describe the dimension-19 replay as more than a corroboration of the computations that the proof delegates to a program. *(Added in the second round, item 8.)*
- It may not say that root ranks 5, 17 or 18 of Theorem 2.4 are closed.

All of this is reflected in the note (Sections 2, 3 and 6).

## Second referee round, 2026-11-29 (dimension 19)

A second referee pass by an AI agent went through the dimension-19 additions again after the fixes above and returned eight corrections. None changes a computed number. Five concern wording (items 1, 3, 4, 7, 8), one the coverage of the separate verifier (item 2), one adds a comparison that had been reported as not reproduced (item 5), and one removes a hard-coded rule from the runner (item 6). They were applied the same day by another AI agent. The changed scripts were run (`independent/d19/run_all.py`: exit status 0, all eight steps pass), but **the changes were not re-audited**. The second referee's own scripts and logs are not part of the package; numbers quoted from them are marked as such.

| # | Correction asked for | What was changed |
|---|---|---|
| 1 | The texts named only the bound of 59 lines in dimension 18 as literature input. The paper's written argument for the 1,584 `A2^12` records uses Lemma 3.4 with `s = 2` ("at least 25 active axes"), which needs the published `b_17 = 48`: 73 − 48 = 25, while the trace bound alone gives 51, hence 22, and then "five cells of capacity five, all saturated" is not forced | checked against the paper (equation (9), Lemma 3.4, Section 3.6.2) and added to the note (Sections 2.2 and 6), to `independent/d19/RESULT.md` and to the list above |
| 2 | `sec36_verify.py` exited 0 on a results file in which the analytic class was deleted and its 1,584 records credited to another class, and on one with shifted class sizes | the verifier now tallies the marking records by shape in its own count and requires the stored class sizes to equal the tally shape by shape (1,584 for the analytic shape). The second referee's two tampered files now give exit status 1 and the genuine file passes. Limit: two of the 29 `A3^8` classes have the same shape, and a shift of records between those two would not be seen |
| 3 | The record-by-record run was filed under "second implementation" | the note and `RESULT.md` now say that it comes from the first implementation only (`sec36_run.py --all-records`: one clique routine, no cross-check), outside `run_all.py`, as a saved log. The log was made before this round; the code of that mode was not changed |
| 4 | Table 10: the texts did not say how the colouring orders were chosen, gave "we do not know the cause" for the five entries not reproduced, and did not say that step 8 checks no Table 10 number | now stated in the note (Section 3, item 5), in `RESULT.md`, in the comment above `TABLE10_EXACT_MATCH` in `sec36_run.py` and in the docstring of `bound_paper_rule` in `sec36.py`: 13 of the 15 matching entries are also the exact-clique values; `D8^3` = 116 came out with the first-pass colouring, which was in the code from its first version and was not changed afterwards; the two second-pass orders were introduced after the first referee had reported which orders give the paper's 78 for `A17E7`, so that agreement is a fit, not a prediction. The runner now checks that exactly these two matching entries differ from the exact-clique value. For the five entries not reproduced, the second referee's experiments are quoted (table below). The texts say that only step 6 compares anything with Table 10 |
| 5 | The `A2^12` orbit rows of Table 9 are reproduced after all, under the sign-free factor permutations together with −1 | `sec36_run.py` now computes that group from the glue code (660 permutations; order 1,320 with −1), verifies its generators as lattice isometries, computes the orbits of the 43,980 marking records and asserts 88 orbits, 81 computed, 7 analytic. For `A3^8` the same recipe gives 57 orbits (168 permutations, order 336), printed as a note; the paper's 29 is the count under our twelve automorphisms. The texts moved this item from "not reproduced" to "reproduced under a group of order 1,320 that the text does not name", and say that the group was looked for |
| 6 | The reduction of the second-pass count by factor exchanges was hard-coded for `D12^2` | the runner applies it to all twenty types by one rule (classes under the exchanges of two equal factors that preserve the glue group, where such exchanges exist). The total is still 540 and every type equals its Table 10 entry; records merge only in `D12^2` (4 to 2) |
| 7 | `RESULT.md` said the paper's two flagged `A3^8` cases are reproduced; the check is existence-only | the texts say so and give the facts: two classes have 472 signed candidates (both with bound 68) and two have 600 (bounds 67 and 68). The runner prints these lists |
| 8 | The abstract said that every finite computation listed for dimensions 19 and 20 is recomputed | replaced, in the abstract, Section 6, the README, `RESULT.md` and the lab report, by this scope: every computation that the proof of `N(19) <= 72` delegates to a program is recomputed from the text (one Stage A row from the authors' verifier) and reaches the conclusion the proof needs; the proof also needs prose that was only read and the published bounds 48 and 59; this corroborates the computations and does not verify `N(19) <= 72` |

**How separate the three programs of Sections 3.6.2–3.6.3 are** (recorded at the second referee's request). Step 7 (`sec36_verify.py`) imports no code of step 6, but it takes `w` and the marks of the representatives from the file that step 6 writes, and it computes clique numbers with `networkx`, which step 6 also uses for its own cross-check. Step 8 (`sec363_referee.py`) imports the lattice models of `niemeier.py`, as step 6 does, and compares exact-clique numbers only.

**Numbers from the second referee's experiments** (from its logs; no script of the package reproduces them, except the columns "exact cliques" and "index order", which are the two values our runner prints). Table 10 type bound when the first-pass colouring order is varied:

| Type | paper | exact cliques | index order (ours) | reverse | decreasing degree | increasing degree | minimum of index and decreasing degree | random orders |
|---|---|---|---|---|---|---|---|---|
| `E8^3` | 59 | 52 | 55 | 55 | 52 | 63 | 52 | 54–64, 59 among them |
| `D12^2` | 88 | 86 | 89 | 89 | 89 | 95 | 89 | 94–97 |
| `A15D9` | 82 | 82 | 87 | 87 | 92 | 102 | 82 | 94–98 |
| `A12^2` | 83 | 80 | 85 | 85 | 85 | 93 | 85 | 88–92 |
| `A9^2D6` | 113 | 108 | 115 | 115 | 115 | 120 | 115 | 116–120 |
| `D8^3` | 116 | 108 | 116 | 116 | 144 | 140 | 116 | 120–128 |

Orbit counts of the 43,980 `A2^12` marking records under the groups the second referee tried before the one of order 1,320: 10 under the group of order 190,080 that our twelve automorphisms generate; 159 under the 660 sign-free permutations alone; and 135, 270, 33, 48, 106, 1,304, 652, 135 under eight other subgroups (of orders 480, 240, 15,840, 7,920, 1,440, 40, 80, 480). Of these, the package computes the count 10 and the two group orders 190,080 and 660; it does not recompute the counts under the other nine groups. The second referee states that 190,080 and 2,688 are the orders of the full groups of signed factor permutations preserving the two glue codes; the package computes these orders for the groups that our automorphisms generate and does not check that they are the full groups.

The first referee's report on the 816-axis cell of `A17E7` (first-fit in index order and largest-degree-first give 78; other orders give 76 to 102; the exact value is 72) is quoted from the record of that session. Of these numbers the package reproduces 78 and 72.
