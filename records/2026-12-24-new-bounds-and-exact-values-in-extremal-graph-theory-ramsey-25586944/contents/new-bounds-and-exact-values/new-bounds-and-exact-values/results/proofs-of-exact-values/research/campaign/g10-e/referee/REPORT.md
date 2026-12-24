# Referee report: g10-e (`enc2.py`, `SOUNDNESS.md`, `cube2.py`, `cert.py`, `ledger.py`)

**Verdict.** I found no clause that excludes a genuine graph, and no false or circular row in `bounds.csv`. The mathematics of
SOUNDNESS.md is correct. There is one real error in the recording logic (issue 1) and several smaller gaps. Issue 1 has not
affected any current row, but must be fixed before `certified.csv` is written.

Line numbers: `enc2.py`, `ledger.py`, SOUNDNESS.md as of commit 9c80690. `cube2.py` as of that commit too; the file was edited by its
owner during the review (later lines shift slightly), as was `cert.py`. I read both diffs, up to the version with `prove(..., early=)`: they change time limits and
early stopping only. `s VERIFIED UNSAT` still needs solver exit 20 and the checker's verdict. Any later edit is not covered.

## Issues

1. **ERROR: `cube2.py` records "s VERIFIED UNSAT" when nothing was run** (lines 111-112, 179-203). If `enc2.profiles` returns an empty
   list then `bases = []`, `ok` stays True, and line 200 appends a row to bounds.csv (or certified.csv) with verdict `s VERIFIED UNSAT`, `proof_bytes`
   0 and both hashes equal to sha256 of the empty string. Line 203 then crashes (`M` is None), so deps.csv gets nothing. `ledger.verified` accepts the row.
   Reproduced in a scratch copy with `cube2.py 22 24 64`. The bound would follow from the written identity (or from clo*n > E), so it is not a
   false bound, but cake_lpr has checked nothing. Fix: exit with an error if `todo` is empty (use `cert.py` or `--profile=0`), and append
   deps before the bounds row. Current rows: none affected (the only cube2 row has bases=4).
2. **GAP (reproducibility): three rows do not regenerate from what is recorded**: (22,24)<=66, (22,25)<=64, (22,29)<=71. Their `encode_args` say only `enc2 E=..`,
   and today's default `build()` gives other hashes. They match exactly with `root='deg'`, so the default root rule was changed
   after they were run. The `deg` rule is sound, so the bounds stand. (22,25)<=64 and (22,24)<=63 are cited by later rows. Fix: put
   root/stars/p4 in `encode_args`, or rerun these three rows. BRIEF.md requires a regenerable sha256.
3. **GAP (reproducibility): a CNF depends on the ledger state at run time.** Rebuilding with today's ledger can use stronger bounds and change the hash. It must be rebuilt from
   deps.csv (`regen.py` does this). Rows have no timestamp, so once rows are spread over bounds.csv, certified.csv and external.csv the "older rows
   only" argument of SOUNDNESS section 4 cannot be audited from the files. Fix: add a time or sequence number.
4. **LATENT ERROR (`enc2.py` 242): false clause when W = 0.** `o[W-1]` becomes `o[-1]`, asserting sum w >= 1. It is unreachable now, because P = 0 makes line 193
   crash first with IndexError (whenever m < E <= n and m >= 2). Fixing only line 193 would expose it: `latent.py` shows the CNF then wrongly
   becomes UNSAT for a real graph. Fix both lines together. No target has E <= n.
5. **DOC GAPS.** (a) `sum_rule`'s docstring requires counter range T >= k; enc2 uses T = max(rhi,chi)+1, which can be smaller. Still sound, as a threshold
   beyond the counter exceeds the proved maximum degree, but this is not written down. (b) SOUNDNESS section 5 does not say what happens for an empty profile list.
6. **MINOR (`cert.py` 46-54).** If the checker stopped reading before the solver's output ended, `proof_sha`/`proof_bytes` could describe only a prefix.
   The verdict is not affected.
7. **SCOPE.** `multi.py` (new, unrefereed here) also appends to bounds.csv, relying on g10c/MULTI.md. No row of it is in bounds.csv yet. I did not review it.

## Verdict per section

| part | verdict |
|---|---|
| S1 C4/C6/C8 | OK |
| S1 deletion principle, min degrees, pair, edge, star, light-leaf rules (enc2 65-66, 114-158) | OK |
| S1 low-degree count (103-112) | OK: q+1 vertices of degree <= t leave >= E-(q+1)t edges; `-c[q]` forbids exactly q+1 |
| S1 max degrees (83-94) | OK |
| S1 `merge`/`total` (17-38, 95-101) | OK: the "<=" clause is emitted only below the cap, so a capped input is never read as an upper bound |
| S1 `whi`, `wsum` (181-193) | OK, except issue 4 |
| trivial CNF (69-80) | OK |
| `pv` numbering (172-175) | OK: 4n+1 clauses and n+1 variables per pair; the assert pins each p-clause |
| S2 labelling and lex proof | OK, see below |
| root/tie-break with rlo < 2 (176-178, 249-256) | OK: escape literal is "deg a <= 1"; the tie-break fires only when w(a) = w(0) >= 1 |
| S3 cubes and cover | OK: the verified cover CNF alone suffices; exhaustiveness of the split is not needed |
| S4 ledger | OK (issue 3 on auditability) |
| S5 identity, parity, budget weights, far variables, profile pruning | OK, re-derived |
| `cube2.py` recording | ERROR, issue 1 |

**Can all symmetry conditions hold at once?** Yes. Root choice and block order (steps 1, 2) fix rows 0..s and columns 0..D-1. Step 3 permutes only the
rest. In rows 1..s the columns >= D are pairwise disjoint sets (C4, C6), so the lexicographic maximum makes them consecutive intervals, and the degree order
inside a block then implies the row order. All root clauses are invariant under step 3. D = 1 under rule `deg`, empty B_j, s = 0, and
isolated or pendant vertices all go through.

**cube2/cert/ledger questions.**
- A failed run cannot be recorded as verified: it needs cadical exit 20 and last checker line exactly `s VERIFIED UNSAT` with exit 0. I fed cake_lpr an empty
  proof, a wrong proof and a malformed CNF; none gave that line. Timeouts, SAT and a failed cover all block recording.
- The cache is keyed by CNF sha256, and UNSAT of a CNF does not depend on where its bounds came from. A leaf cached in a `--hyp` run is reused only for the identical CNF. No leak.
- `--hyp` and `--only` force dry, even with `--dry=0` (tested for `--hyp`). `cert.py` has no such option.
- Deps: complete. For every row I could rebuild, the bounds asked for by `build` are exactly those listed.
- Circularity: a monotone step does cite larger cells (e.g. U(22,22) from (22,23)), so order by m+n is not an argument. The time order is, and it holds for all 26 rows of the file.
- Each cited bound is at most one elementary step; the min-degree step is computed correctly.

## Tests (all in `referee/`, none use validate2.py)

Main device: section 1 uses U only as "every G-S has at most U edges". So I feed `build` the exact maximum for subgraphs of the given graph, which is
much tighter than ex and exercises every deletion rule on arbitrary graphs. The labelling is my own code; x is fixed by assumptions.

- `reftest.py small 9`: all 1015 classes of girth >= 10 graphs with m,n <= 6, m+n <= 9. Exact ex by exhaustion. 3762 fixed-graph checks SAT; 36 cell checks and 20
  profile-wise cell checks agree with brute force (SAT at ex, UNSAT at ex+1); in 50 (m,n,E) cases the classes of all CNF models equal the classes of all graphs. 0 bad. 906 crashes, all E <= n (issue 4).
- `reftest.py rand 1 40`, `rand 2 45`: random graphs up to about 14 x 17, with isolated and pendant vertices, disconnected, columns of size >= 4: 857 + 695 SAT, 0 bad. 46 + 34 crashes, all E <= n.
- `wit.py 1 80 30`: perturbed witness graphs, m+n <= 30, minimum degrees up to 3: 1022 SAT, 0 bad. `wit.py 3 80 47`: m >= 20, m+n <= 47: 60 SAT, 0 bad.
- Sensitivity check, `wit.py 7 25 26 low` (bounds made false by 1): 3944 of 3944 rejected, as they should be.
- `profcheck.py 30`: 1131407 profiles in 85148 lists; 629572 excluded by enc2, each confirmed infeasible by my own DP. 0 unjustified.
- `regen.py`: every dep of every bounds.csv row is a correct step from an older row. Hashes match for 23 of 26 rows, the other 3 as in issue 2 (`variants.py ... deg` matches all 3).
- (22,24)<=62: profile list, all 4 CNF hashes, combined hash and proof hash match. Leaf `2^11 3^12 5^1` rerun: cadical UNSAT, proof 8841676 bytes,
  same sha256 `36e80ec0...`; cake_lpr: `s VERIFIED UNSAT`.
- Binaries match SHA256SUMS. `check_cnf_hashes.py` on 7 cited older cells, (15,21), (15,23), (18,22), (19,23), (20,21), (20,23), (20,25): all OK.

## Not checked
- The other three leaves of (22,24)<=62 and the proofs of all other rows were not rerun; the older ledgers only by the hashes above.
- `encode.py`: I read the parts used by enc2 (side constraints, lex, counters, pair and sum rules), not the rest.
- `dual=True`, `p4=True` (the p4 formula reads correctly but was not tested; no caller uses it), `multi.py`, `g10c/`.
- `cube2.py` splitting was reviewed by reading only; no split cell exists in cubes.csv yet. The (22,25)<=63 run was in progress.
- Correctness of cake_lpr itself, and SOUNDNESS's credit of Lemma 2 to thread g10-c.

## Incident
One of my scripts (an early version of `variants.py` that built many CNFs with p4 in one process) grew to about 11 GB, above the 1.5 GB I was allowed, and was killed by the
kernel at about 07:48 UTC. The kernel log names only my process. The running `cube2.py 22 25 63` (started 07:45) survived. Runs near 07:47-07:48 may have been slowed. Later
build and test scripts ran under `ulimit -v`. The scratch-copy run `cube2.py 8 9 17` started cake_lpr with its default 2200 MB heap next to cadical, so it probably also went briefly
over the memory and one-core limits. A profile enumeration of mine also overran 100 s (120 s) before I stopped it.

---

# Round 2 (2026-12-23)

Reviewed: the files as of commit ed16dfd (`enc2.py`, `cube2.py`, `cert.py`, `audit.py`, `multi.py` dated 07:58; bounds.csv of 08:05). Line numbers refer to that state.

**Verdict.** Section 6 and `blocks=True` are sound. Issues 1, 2, 4, 5 and 6 of round 1 are fixed; 3 is fixed for this thread's own rows; 7 is unchanged in scope. I found no way for the drivers to record an
unverified result, short of a corrupted `leaf_cache.csv`. (22,25)<=63 passes every check I made. `audit.py` does what its docstring says except for the holes R2-R5 below. None of them affects a current row.

## Issues

- **R1 (what audit.py means).** A clean audit is not evidence that a proof exists. I fabricated the FALSE bound (10,14)<=26 (the table value is 28, with a witness) with correct CNF hashes and invented proof
  hashes: audit says OK. The docstring says "without solving", so this is not a bug, but README/reports must not present the audit as verification of proofs. Only a rerun does that.
- **R2 (audit.py 27): duplicate rows are hidden.** `mine` is a dict on (file,m,n,ub), so if a cell appears twice only the last row is audited. A bad row placed before a good one gives "OK". Fix: report duplicates. There are none now.
- **R3 (audit.py 72-92): the row's own `proof_sha`, `proof_bytes` and `runs=` are not compared with cubes.csv** for cube2 rows. A changed `proof_sha` passes. For (22,25)<=63 I checked them separately and they agree.
- **R4 (audit.py 96-97): exit status is always 0**, also with bad rows, and asking for a cell that is not there prints `ok 0 bad 0`. Fix: nonzero exit if bad > 0 or nothing was audited.
- **R5 (audit.py 39-45): a run on selected cells does not audit the cells they cite**, not even their verdict. Use the full run. Also, `monotone` is accepted over several steps (line 62: p >= a, q >= b), while the docstring says one step. That is still true mathematics.
- **R6 (cache trust, cube2.py 120-139).** Leaves are taken from `leaf_cache.csv` on its word, and cubes.csv does not mark them as reused. The file is now untracked, so its history is not visible. A
  corrupted or edited line would go straight into cubes.csv. No sign of this: all sampled leaves reproduce. Suggest a random rerun of leaves before publication.
- **R7 (labels).** `cube2.py` 208 writes `root=w` even when `--profile=0` with E <= m would use `deg`. `audit.py` 73 stops with an AssertionError on `profile=0` rows. Neither occurs in the queue.
- **R8 (format).** `certified.csv` will be written with column `ub`, while BRIEF.md asks for `ex`. `ledger.py` reads both; other threads' readers may not.

## 1. Section 6, `blocks=True`: OK
Step 1 of section 2 leaves the order of equal-degree root columns free, and the rest of the proof uses only that degrees are non-increasing (so that an empty B_j is followed by empty ones). Sorting ties by the largest degree in B_j is
therefore compatible with steps 2 and 3 and with the lex proof. In the code: `diff` can be made true whenever deg j > deg j+1 (take t = deg j, which is >= clo+1); t > rhi or t <= rlo needs no clause; row 0 is excluded
on both sides; for j+1 >= D the guard x[0][j+1] is false; the auxiliaries are used one way only, so their intended values satisfy everything.

Tests (own labelling with the section 6 tie-break):

| run | fixed-graph checks | equal root columns with different maxima | bad |
|---|---|---|---|
| `blocktest.py small 9` (all classes, true ex and graph-specific U) | 2798 SAT | 300 | 0 |
| `blocktest.py rand 1 45`, `rand 2 40` | 560 + 472 SAT | 269 + 202 | 0 |
| `wit2.py 1 40 30`, `wit2.py 3 45 48` (perturbed witnesses) | 484 + 42 SAT | 156 + 4 | 0 |

- Root columns of degree 1 occur in 1860 + 273 + 242 of the checks in the first two lines.
- With the ties deliberately put in the wrong order, all 771 CNFs reject the graph, so the clauses do act and the tests can fail.
- `small 9` also: 36 cell and 20 profile-wise SAT/UNSAT answers agree with brute force; in 54 (m,n,E) cases the classes of all models equal all classes.
- Limits: brute force only up to m+n = 9; only 4 checks with different maxima came from graphs with m >= 20.

## 2. Fixes and scheduling: OK
- Empty profile list: exits before anything is written (also `multi.py`). Deps are written before the row. If a run dies between the appends, an orphan deps block remains; the audit then treats order more strictly, not less.
- E > n is enforced before the `w` clauses, so the W = 0 clause is unreachable. The three old rows now say `root=deg` and regenerate. No row of round 1 changed in its other fields.
- `probe`, `ptl`, `early` only decide when to stop. A verified result still needs solver exit 20, checker exit 0, last line `s VERIFIED UNSAT` and an uncut stream. If the solver finishes just as it is stopped, the result is still whatever the checker says.
- `driver.py` (scratch copy, stand-in binaries): checker rejects, crashes after printing the verdict, is silent, or stops reading; solver killed, times out, or says SAT; only the cover fails. None recorded a row. Honest and honest-split runs did.
- `earlytest.py`: stopped by signal or with exit 0 gives TIMEOUT even if the checker prints the verdict; exit 20 with a rejecting checker is not accepted.

## 3. audit.py (`foolaudit.py`, scratch copy)
Caught: missing leaf, missing cover, wrong leaf hash, leaf not verified, bound lowered in bounds.csv, cited bound lowered, dep removed, self-citation, 2-cycles in each order of the deps blocks (in one order only the other
row of the cycle is flagged, so read the total, not one line). Not caught: R1, R2, R3.
On the real files: `ok 28 bad 0`, 28 rows.

## 4. (22,25)<=63: OK
- `audit.py 22,25,63`: OK (20 s).
- `splitcheck.py` (own code): 9 profiles, all present; 493 rows with 493 distinct CNF hashes, all verified; byte total and combined proof hash agree with bounds.csv.
  Profile 2^11 3^14: 438 leaves + 1 cover; 2^12 3^12 4^1: 46 leaves + 1 cover; the other 7 were refuted whole. Both split trees are complete: no missing child, no leaf that is also an inner node.
- `rerun.py 11 5`: 5 random leaves under 10 s (6 3 3 3 3 4 3 14; 18; 6 3 3 3 3 4 25; 13; 6 11) and the cover, all of profile 2^11 3^14, with my own unit clauses. All 6: CNF hash, proof hash and proof size match, cake_lpr `s VERIFIED UNSAT`.

## Not checked in round 2
- The other 487 runs of (22,25), including every leaf over 10 s and the cover of 2^12 3^12 4^1, were not rerun. (22,26)<=65 was only audited.
- `certified.csv` did not exist yet; the (22,27) run was in progress. `multi.py`/`g10c` mathematics is still unrefereed (no bound rests on it).

A first attempt at `rerun.py` failed for all six because my `ulimit -v` was too small for cake_lpr's address space; the checker did not start. The results above are from the second attempt. All runs stayed on one core.

---

# Round 3 (2026-12-23): the target rows in certified.csv

State reviewed: commit bb06acc. `enc2.py`, `cube2.py`, `cert.py`, `ledger.py`, SOUNDNESS.md are unchanged since round 2.

| row | lower bound | upper bound records | rerun sample | verdict |
|---|---|---|---|---|
| (22,27) ex 66 | OK | OK | 9 of 1016 runs, 0 bad | **PASS** |
| (22,29) ex 69 | OK | OK | 9 of 782 runs, 0 bad | **PASS** |

PASS means: the witness is right, the argument and the records are complete, and every sampled run reproduces. It does not mean that I reran all 1798 runs.

## 1-2. `round3.py` (own code, imports nothing from the project)

| check | (22,27) | (22,29) |
|---|---|---|
| witness file | `b468_m22_n27_e66.g6` | `b468_m22_n29_e69.g6` |
| edges, sides, girth (BFS from every vertex) | 66, bipartite 22+27, connected, girth 10 | 69, bipartite 22+29, connected, girth 10 |
| column minimum E - U(m,n-1) | 67 - 65 = 2 | 70 - 68 = 2 |
| size multisets with that minimum | 101, of which 6 survive ball counting | 77, of which 4 survive |
| profiles in cubes.csv | exactly these 6 | exactly these 4 |
| split tree | 2^14 3^13: 1010 leaves, 53 inner nodes, 1 cover, nothing missing | 2^17 3^12: 778 leaves, 40 inner nodes, 1 cover, nothing missing |
| other profiles | 5, each refuted whole | 3, each refuted whole |
| runs, proof bytes, combined proof hash | agree | agree |
| own rows reached by citations | (22,23)<=61, (22,24)<=62, (22,25)<=63, (22,26)<=65 | the same, and (22,27)<=66, (22,28)<=68 |
| citations followed | 264, ending in 35 rows of the older ledgers | 360, ending in 37 |

Every citation is trivial, a verified row, or exactly one minimum-degree deletion or one monotone step from a verified row. Each cited row of this thread has its deps block earlier. No cycle.
The older rows are taken at their recorded verdict.

## 3. Scripts
- `audit.py`, all rows: `ok 37 bad 0`, exit 0 (100 s).
- Round 2 issues: R1 (docstring now says it is not proof verification), R2 (duplicates), R3 (totals), R4 (exit status, missing cell) are fixed; for R5 the docstring now warns about selected cells. I reran `foolaudit.py` with consistent fabricated totals: all 14 tampered versions exit 1. A row that is
  fabricated consistently still passes, as the docstring now says. `monotone` over several steps is still accepted by the code (harmless; `round3.py` finds only single steps in use).
- `recheck.py`: it does bypass the cache. It never reads `leaf_cache.csv` and calls `prove` directly. In a scratch copy with a cache full of "verified" lines and a stand-in solver, the
  solver was called for each run and the wrong proof hashes were reported (exit 1).
- **R9 (minor, recheck.py 9-32):** for a row that does not exist it prints `runs 0 bad 0` and exits 0. It should fail if nothing was picked.

## 4. Rerun sample (`rerun3.py`, seeds 2027 and 2029)
Per row: 2 random runs over 20 s, 1 random run from a profile with a column of size >= 4, 5 random others, and the only cover. CNFs rebuilt from deps.csv with my own unit clauses.
All 18: CNF hash, proof hash and proof size match, solver exit 20, cake_lpr (heap 1200) `s VERIFIED UNSAT`.
- (22,27): 2^14 3^13: `5 5 2 2` (34 s recorded), `5 3 3 3 2 2`, `6 3 3 3 3 3 3 3 3 13`, `5 3 3 9`, `6 3 3 3 3 4 3 27`, `5 4 3 2 2 15`, cover; 2^16 3^9 4^2 whole (41 s); 2^17 3^8 4^1 5^1 whole.
- (22,29): 2^17 3^12: `6 3 3 3 3 3 3 3` (32 s), `7 28`, `5 3 3 3 2 3 3 23`, `6 19`, `5 4 3 2 2 2 25`, `6 3 3 3 3 3 3 6`, cover; 2^18 3^10 4^1 whole (57 s); 2^19 3^9 5^1 whole.

## Not checked
- The other 1780 runs of these two rows. In particular the longest one, (22,27) 2^15 3^11 4^1 whole (96 s, 458 MB), was not drawn.
- For the cited rows (22,23), (22,24), (22,25), (22,26), (22,28): hashes by `audit.py`, plus the round 1 and 2 samples for (22,24) and (22,25). The proofs of (22,23), (22,26), (22,28) were not rerun.
- (23,26), as asked.

## Correction to the Round 1 incident note
The kernel log also shows a kill at uptime 5168 s, about 07:55 UTC, which I did not report: a cake_lpr with a 2.26 GB heap, killed when the memory group was full (14.0 GB). Six cake_lpr processes
were running. This was during my round 1 tests. One Python process in the kernel's list (about 0.4 GB) fits my `wit.py` run of that minute, so I probably added to the pressure. The killed process does not fit any run of mine at that time,
so it was most likely one of the owner's, but I cannot prove it. A killed checker cannot be recorded as verified (round 2, section 2). A third kill, at 3962 s (about 07:35), was before I started.
During round 3 there were no new kills. `cube2.py 23 26 66` was running at 08:38 and was gone by 08:44, with no row in certified.csv; I did not stop it and do not know why it ended.
