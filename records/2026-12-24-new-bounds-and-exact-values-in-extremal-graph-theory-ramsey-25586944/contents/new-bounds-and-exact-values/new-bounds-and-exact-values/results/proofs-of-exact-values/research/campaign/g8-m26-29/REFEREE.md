# Referee report: campaign/g8-m26-29

Reviewed: commit 0573830 (encode_root.py sha256 4e263e73..., shapes.py 21d425d8...). encode_root.py and validate.py were edited in the
working tree at 09:18-09:20 while I was testing. All tests below except the (26,27) ledger check, its reruns and lemma6.py ran before
that. `build()` and `write()` are unchanged by the edit.

## Verdicts
| item | verdict |
|---|---|
| Method (Lemmas 0-5, shapes.py, encode_root.py `build`) | **accept** |
| Chain table (20 steps) | **accept**, as implications |
| cases_26_26_88.csv, "if ex(25,26)<=85 then ex(26,26)<=87" | **accept** |
| live/cases_26_27_90.csv (not committed) | **not a proof yet**: 368 of 372 cases verified, 4 timed out |
| Other SAT jobs | nothing to referee |

## 1. Chain
Recomputed by a script and by hand. All 20 steps hold. Minimum degrees are 3/3 (rows/columns) in every SAT job except step 5, which gives
rows >= 3, columns >= 2. Two columns of degree 2 there would leave 90 edges on (26,27), against 89. **Only step 5 needs a nonzero
parameter: r2=0, c2=1.** Every deletion step leaves exactly one edge more than the cited bound. External inputs used are exactly the
five listed. Orientation (26 = rows) is consistent.

## 2. Lemmas, checked by hand
- **1.** Correct. Losses are 2 per degree-2 row and 1 per size-2 column, each vertex occurring once in a ball. A size-2 column on a degree-2
  row loses 3 = 2+1. So kc = (M+2r2+c2)//5 and kr = (N+2c2+r2)//5 are right.
- **2.** Correct double count.
- **3.** Correct. Capping other columns by w0, or w0-1 when smaller than the root, is just maximality plus the tie-break.
- **4(a),(b).** Correct; the losses are charged globally, so the tests are weaker than necessary, never stronger.
- **4(c).** Correct: KD-(2K+2D-4) = (K-2)(D-2). The losses 2(kc-3), 2(kr-3) need kc,kr >= 3, true for every job (not stated).
- **5.** Correct. Every clause compares the maximal labelling with one swap of adjacent, equal-length blocks, so all hold at once. Root and
  child rows/columns do not affect the free part. The lists of leaves in swapped blocks are contiguous and of equal length.
- **Counting constraints.** Correct. Shared-row pairs are unique (no C4), so the weighted sum is w(c). Auxiliaries are forced only upwards.

## 3. Code against lemmas
No dropped case and no too-strong clause found. `opts` is empty only if the remaining rows cannot all reach degree 3 for any allowed z, so
returning None is right. `spare` is r2 minus the degree-2 root rows, always 0 or 1. Column totals are exact in `size_types` and in the CNF.
The triple clauses are equivalent to "no C6" given "no C4". `parts.py` checked `card`, `lex`, `at_least`, `weighted` on all assignments of small inputs: 7016 checks, all right.

## 4. Own enumeration (ref_enum.py, no import)
(26,26,88,0,0): **257**. (26,29,94,0,1): **2881**. Sets, not only counts, equal shapes.py for all 12 SAT jobs and 360 small sets with r2,c2 in
{0,1}: 0 of 372 differ. Counts for the 12 jobs are in cmp_lists.log.
Limit: this enumeration applies the same Lemma 4 filters, so it tests the code, not the lemmas. Items 2 and 5 test the lemmas.

## 5. Own graph tests
- **graphs.py**: 385 real graphs (7 seeds; certificates with deletions, 60% with random re-completion), own root choice and maximal labelling.
  All were in my list and theirs, and accepted by their CNF with and without ordering. (For m > 28 their list was tested by its filters only.)
- **step5.py**: 60 graphs with M 24..28, N 27..32, r2=0, c2=1, 35 with a real degree-2 column, up to the extremal edge count: all accepted.
- **sumw.py**: 3000 graphs, lower <= true sum of w <= upper always; the lower bound is attained. Without the column loss 223 would fail, without the row loss 136.
- **simple.py**: own plain encoder against theirs on 24 sets from (14,14) to (20,21): all decided, all agree (15 SAT, 9 UNSAT).
- **Mutations** (40 graphs each). Caught: cap w0-1 for all, ball cap -1, row ball -1, no spare, kr without losses, reversed order for free columns /
  rows / children / root rows, tie-break in shapes.py, losses in 4(a) and 4(b), max_degree without losses.
  **Not caught** by graphs.py: removing either loss in 4(c). sumw.py covers those directly.
  Two further ordering mutations (lexchild, lexblock) printed no result, so I replaced them by reversed-order versions, which were caught.

## 6. Ledgers
- **(26,26,88)**: 257 rows, no duplicates, set equal to my list, all `s VERIFIED UNSAT`, 257 of 257 CNF hashes regenerated. 10 random cases with
  recorded time < 4 s re-solved and re-checked: 10 of 10 verified, proofs byte-identical (sha256).
- **(26,27,90)**, scratch copy: 372 rows, set equal, all hashes match, 10 of 10 reruns verified and identical. **Four cases hit the 900 s limit:**
  44/43/333/33, 433/43/43/33, 43/43/43/333 (each with sizes 44444333333333333) and 43/333/333/33 (sizes 4444444333333333).
  So step 2 is open, and with it steps 3-20.

## Problems, all minor for the accepted items
1. Step 2 has four uncertified cases (above). The README does not claim it.
2. README lists `certified.csv` and `deps.csv`; neither exists.
3. BRIEF.md also has (26,34)=104 with m >= 26. README neither covers nor mentions it. It calls (27,31), (29,29) "assigned", but BRIEF.md does not list them.
4. Lemma 4(c) should state that it needs kc, kr >= 3.
5. validate.py `real` would not notice a missing loss in 4(c) reliably; add the direct sum check.
6. The code changed during review: a "Lemma 6" split on the first leaf row, with no proof in the README. The idea looks sound: ones come first in each
   class by the column ordering, and a leaf row has d-1 free ones. lemma6.py: 1500 graphs, each in exactly one sub-case. It still needs a written proof,
   driver and ledger support that shows all sub-cases are present, and its own review. **This report does not accept it.**

## Not checked
- The five (25,n) bounds: taken as hypotheses.
- The other 247 and 358 verified cases were not re-solved, including the longest (799 s). For them I rely on the ledger's recorded verdict.
- cake_lpr and CaDiCaL themselves. PySAT was tested only as in parts.py.
- Resource note: parts.py, a few seconds of tiny in-process solves, overlapped with my graph test. Otherwise one solver at a time.
