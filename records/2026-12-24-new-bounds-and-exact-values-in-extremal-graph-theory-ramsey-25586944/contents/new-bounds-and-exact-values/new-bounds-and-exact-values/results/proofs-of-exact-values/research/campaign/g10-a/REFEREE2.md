# Second referee report: (22,33,76), (23,31,75), (23,33,78) and chain23 (girth >= 10)

Everything below is **conditional** on the listed outside inputs, which I did not check. "PASS" means: the refutation follows from those
inputs. No failure was found that affects a refutation. Scripts and logs are in `referee2/`. Hash comparisons and reruns were made against
the ledgers as they stood on 2026-12-23, 08:50 to 09:45 UTC.

## Verdict per cell

| cell | verdict | exact outside inputs |
|---|---|---|
| (23,31) <= 74 | **PASS, conditional** | chain23 route: ex(22,27)<=66, ex(22,29)<=69, ex(22,31)<=72. The original route assumes ex(23,30)<=72, and that value alone is enough (finding 1). |
| (23,33) <= 77 | **PASS, conditional** | as run: ex(22,29)<=69, ex(22,31)<=72, ex(22,33)<=75, ex(23,32)<=75. In fact ex(23,32)<=75 alone is enough (finding 1). |
| (22,33) <= 75 | **PASS, conditional** | ex(21,32)<=72 and ex(22,31)<=72 |

All cells also use the older certified ledger rows named in the `assumes_*.csv` files.

**chain23: PASS, conditional.**

| step | verdict | exact outside inputs |
|---|---|---|
| (23,30) <= 73 | PASS, conditional | ex(22,27)<=66, ex(22,29)<=69 |
| (23,31) <= 74 | PASS, conditional | ex(22,27)<=66, ex(22,29)<=69, ex(22,31)<=72, plus the row above |
| (23,29) <= 71 | PASS, conditional | ex(22,25)<=63, ex(22,27)<=66, ex(22,29)<=69, ex(23,28)<=70 |

## Findings (none breaks a refutation)
1. **Two of the original claims are one-line averaging from one assumed value.** With 75 edges on 31 columns some column has degree <= 2;
   deleting it leaves >= 73 edges, against ex(23,30)<=72. With 78 edges on 33 columns, deleting such a column leaves >= 76, against
   ex(23,32)<=75. So for these two runs the covers add nothing to those assumptions, and the assumption lists are longer than needed.
   This does not apply to chain23, which uses only ex(23,30)<=73: there the covers do real work. It does not apply to (22,33) either.
2. `minimal_assumptions` is sound but not minimal. It keeps the *plan* unchanged; it does not look for a shorter proof. "Minimal" is misleading.
3. In the assumes files, the label "ASSUMED mindeg-deletion:ex(a;b)<=k" hides an assumed value that has no line of its own: ex(22,31)<=72
   for (22,33). A reader who counts only "ASSUMED table value" lines misses it.
4. `certify2.py` resumes by key and does not compare the stored `cnf_sha` with the current CNF. A stale ledger line would be accepted.
   It did not happen here: I regenerated every CNF of these cells (check 6).

## Numbered checks

**1. Lemma 6 and the coarse encoder, by hand: DONE, PASS.**
- Lemma 6: both sums count row-column pairs, and size-2 columns contribute 2 to W and 2 to Q, as in the code.
- Ball: sq(v)-p(v) = sum over big j of (|j|-1)(|j|-2). Replacing -B by (1-B)-1 adds sum(w) to the bound, so m-1+p(v)+sum(w) is exact.
- `counter` is an exact two-sided unary counter, including the constant cases. Maximum b = 0: the counter has length 1 and its output is
  forbidden. Maximum b = class size: no clause is added and the index stays in range. Empty type list: the row is contradictory, as it should be.
- s is forced by p and b, since column sizes are exact. The pair count n-#big is right because two size-2 columns cannot be equal.
- Symmetry: the coarse constraints depend on a row only through p, so rows of equal p and columns of equal size can be permuted. The
  largest-vector argument of Lemma 5 works with the full B row.
- p-cover: weights p^2, cap m^2-m-W+Q; correct. Type cover: one extra 0/1 tally per p-value fixes the number of rows for each p; correct.
- `ub()` with the assumed tier: only one deletion step from a certified or assumed value; ties prefer the unconditional one. Sound.

**2. Own recomputation (`lists.py`, no import of the thread's code): DONE, PASS.** It uses only the bounds in the assumes files.

| cell | profiles | p-distributions, mine / ledger | type distributions, mine / ledger |
|---|---|---|---|
| (22,33,76) | 42 = 42 | 18 / 18, sets equal | 1188 / 1188 and 2479 / 2479, sets equal (3667) |
| (23,31,75) | 101 = 101 | 0 / 0 | - |
| (23,33,78) | 77 = 77 | 0 / 0 | - |

So (23,31) and (23,33) need no graph search. For (23,32,76), out of scope: my 127 p-distributions equal the plan's set; its runs were not refereed.

**3. Assumes files: DONE, PASS.** All 17 + 14 + 14 lines are right: certified values match the ledgers, derived values were recomputed.
- Assumed values: (22,33): ex(21,32)<=72, ex(22,31)<=72. (23,31): ex(22,27)<=66, ex(22,29)<=69, ex(22,31)<=72, ex(23,30)<=72.
  (23,33): ex(22,29)<=69, ex(22,31)<=72, ex(22,33)<=75, ex(23,32)<=75.
- Nothing else is used: my lists read only these files and agree, and rebuilding the files with the thread's code gives the same lines.
- Dropping assumptions is sound: the final plan is recomputed from the reduced set, and fewer bounds can only allow more types.

**4. Tightness: DONE, PASS.** Every CNF was SAT.

| test | graphs | coarse, symmetry off | coarse, symmetry on | fine, symmetry on |
|---|---|---|---|---|
| certificate graphs as unit clauses (125 with m <= n, 95 transposed) | 220 | 220 SAT | 220 SAT | 220 SAT |
| random girth >= 10 graphs as unit clauses | 150 | 150 SAT | 150 SAT | 150 SAT |
| free solve, graph not given (5 certificate, 60 random) | 65 | - | 65 SAT | 65 SAT |

- 165 of the 220 and 107 of the 150 have a row with ball slack 0. In 148 of the 220 the type list came from the real deletion bounds.
- "Symmetry on" used a labelling that no adjacent swap improves, which is all the clauses require, not a proven global maximum.
- A free solve of the (19,24) graph did not finish in my time limit and was dropped from the free test. It is not a failure.

**5. Mutants: DONE.** 30 mutants (`mutants.py`, `mutants.txt`); the unmodified control passes everything. SMALL = 22 small cells, COVER = cover
CNFs, LISTS = my own lists, WITNESS = 14 certificate and 30 random graphs.

| mutant | effect | caught by |
|---|---|---|
| ball bound -1 (coarse P01, fine H01), wrong ball weight (P10) | unsound | SMALL, WITNESS |
| pair count -1, +1 (P07, P08) | unsound | SMALL, WITNESS |
| largest b forbidden (P09), a type removed in the encoder (P13) | unsound | SMALL, WITNESS |
| g-lex without its condition (P06), row symmetry ignoring p (P11) | unsound | SMALL, WITNESS, free solve |
| column lex reversed (P05, H03), fine row symmetry by p only (H02) | unsound | WITNESS and free solve; **not SMALL** |
| p-distribution omitted (C01), cap -2 in the list only (C02) | unsound | SMALL, COVER, LISTS |
| wrong Cauchy-Schwarz cut (C03) | unsound | all four |
| cap -2 in list *and* cover (C04) | unsound | SMALL, LISTS; **not COVER** |
| cap -40 in list and cover (C05) | unsound | SMALL, LISTS, WITNESS; **not COVER** |
| split loop too short (S01) | unsound | SMALL, COVER, LISTS |
| star bound off by one (R01), type dropped from the list (R03), deletion step too low (R04) | unsound | LISTS, WITNESS; **not SMALL, not COVER** |
| (local) made strict in Lemma 4 (R02) | unsound | **LISTS only** |
| cover total -1 (V02) | unsound cover | COVER |
| cover cap -5 (V04) | unsound cover | **none of the four**; caught by the leave-one-out test below |
| ball +1 (P02), half of C8 (P03), C6 big-column clauses dropped (P12), cover cap +1 (V03) | weaker or stricter, sound | not caught, harmless |
| one C8 cyclic order dropped (P04) | weaker, sound | SMALL (invalid models) |
| cover blocks only the first m-1 slots (V01) | none: the totals fix the last slot | not caught, harmless |

- The thread's own tests and covers do not protect the type lists (R01 to R04) or a wrong cap shared by list and cover (C04, C05). Those
  steps rest on the written lemmas and on the independent recount of check 2.
- Leave-one-out (`leaveout.py`), original covers: removing any one of the 42 profiles, any one of the 18 p-distributions, or any of 25 + 25
  sampled type distributions makes the cover SAT. With empty lists the p-covers of (22,33) have exactly the 18 listed solutions.

**6. Completeness and reruns: DONE, PASS.**
- Keys: planned = ledger for (22,33) 3730, (23,31) 102, (23,33) 78. None missing, extra or duplicated. All are `s VERIFIED UNSAT` except the
  two timed-out coarse cubes of (22,33), whose type covers and 3667 fine cubes are all verified.
- CNFs: **all 3910** were regenerated and every `cnf_sha` matches, including all 3667 fine cubes.
- Rerun with cadical and `cake_lpr`: all 225 covers of the three cells (both type covers included), all 16 finished coarse cubes and 200
  random fine cubes. 441 times `s VERIFIED UNSAT`, and all 441 proof hashes match.

**7. Own encoder (`ownenc.py`): DONE, PASS, and extended to every case.** It imports nothing from the thread or pysat, and writes
girth as "at most one path of length <= 4 between two rows". These are plain solver verdicts without checked proofs.
- Its own test: 66 small cells agree with the older encoder, 0 mismatches. I stopped it before (10,7) with 17 edges and up.
- Fine cubes: 100 of 100 random ones UNSAT (symmetry and ball on); 40 of 40 UNSAT with symmetry off.
- Fine cubes with the ball constraint off: 6 tried, 3 UNSAT, 3 timed out at 120 s. I stopped this run because it was slow.
- **All 18 coarse cubes UNSAT**, including the two that timed out in the ledger run (377 s and 274 s here).
- **All 3667 fine cubes UNSAT.** So my own lists and encoder refute (22,33,76) a second time, with the coarse cubes alone or with the split.

**8. chain23: DONE, PASS.**
- (a) Own recomputation from its assumes files: (23,30,74) 135 profiles, no allowed row type at all; (23,31,75) 101 profiles and (23,29,72)
  135 profiles, no p-distribution. All assumes lines are right.
- (b) At 75 edges Lemma 1 needs only ex(23,30)<=73, since 75-73 = 2; no other step uses (23,30). And ex(23,29)<=72 is right: 73 edges on
  23 rows have a row of degree <= 3, and deleting it leaves >= 70 > 69.
- (c) No circularity. (23,30) uses neither (23,29)<=71 nor (23,31), and (23,31) uses only (23,30)<=73. At commit 729ac59d17f3 the dependency
  graph of the 42 inputs is acyclic, and the closures of the five inputs used contain none of (23,29), (23,30), (23,31). All 42 lines of
  `inputs.csv` match the cell files, which are all marked complete. That mark is g10-theory's; I did not check those proofs.
- (d) All 136 + 136 + 102 covers were regenerated from the exact inputs above: every `cnf_sha` matches, every rerun is `s VERIFIED UNSAT`, and
  every proof hash matches.
- Label: "ASSUMED table value" for (23,30)<=73 is not a table value (the table has 72). The README says so, the csv does not.

## Not checked
- The outside inputs, and the older certified ledger rows beyond comparing values.
- (23,32,76), except for its case list.
- The correctness of `cake_lpr`. My own encoder's UNSAT answers have no checked proofs.
- The reduction from graphs to CNFs is checked by hand and by recomputation; it is not formally verified.
