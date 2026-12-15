# Step 4 audit: 2-mode MI exclusion for the [21,8,8]_2 classes (R_{F2}(D) >= 22)

Auditor: independent check, 2026-11-26. The swarm folder was only read, never changed. Nothing was
sent or uploaded. All scripts, logs, CNFs and proofs are in this folder.

## Verdict

**Step 4 is now independently decided for all 78 of 78 class pairs. Every pair agrees with the swarm:
77 pairs are UNSAT (no permutation makes them mutually intersecting) and the AG(2,3) self-pair (#4,#4)
is SAT, with exactly 7,776 MI copies.** So the swarm's Step 4 is independently confirmed.

How each pair is certified (file ids; for the swarm ids see the table):

| Certificate | Pairs | Which |
|---|---|---|
| **DRAT and exact search** | 49 | 47 from phase 1, plus (10,6) and (10,8), upgraded in phase 3 |
| **DRAT only** | 23 | 18 from phase 1, plus the 5 phase-2 pairs (6,6), (8,6), (8,8), (10,10), (12,10). For the phase-2 pairs the exact search also confirms the hardest branch. |
| **Exact search only** | 5 | (12,6), (8,9), (9,9), (12,12), (12,8). The DRAT upgrades for these were tried and are partial, see the optional section. |
| **SAT, both methods** | 1 | (4,4), with the 7,776 count confirmed by both methods |

- **DRAT and exact search:** a DRAT proof checked by drat-trim, plus my independent exact search.
- **DRAT only:** the solver and the proof checker are not trusted; the trusted parts are the CNF
  encoding, the written symmetry and reduction arguments, and drat-trim.
- **Exact search only:** these rest on my C++ search alone, which is independent code with a
  lossless symmetry argument but no certificate.

The 13 bonus pairs with the zero-coordinate code #11 are all UNSAT: 10 by both methods and 3 by DRAT
only.

**Bottom line:** Step 4 is independently proved, computer-assisted.
- 72 of the 77 UNSAT pairs carry checked DRAT certificates.
- The other 5 rely on the auditor's exact search.
- None of it uses the swarm's code or its cov2/cov3 shortcut.
- The C20/codim-1 lemma is re-proved from scratch for each E that is needed. Aut(C20) of order 23,040 is
  recomputed, and the isomorphisms are explicit and checked.

## What was checked, and how

Numbering is the file index in `all_21_8_8_codes.txt` (0..12). #4 is AG(2,3). #11 is the zero-coordinate
code C20+0. #6, #8, #10, #12 are the odd C20+1 codes. The swarm verifier IDs are also listed in the table
(map taken from THEOREM_LB22.md).

The pairs are the 78 unordered pairs (self-pairs included) of the 12 B_1 = 0 classes. As a bonus there
are also the 13 pairs with #11. The swarm handles those by the [20,12,5] argument, which the previous
audit checked by hand. Odd and odd-even pairs are decided **directly on 21 coordinates**, so Lemma 3 /
Corollary 3.1 (C20 against codim-1 subcodes) is *not* used anywhere in this audit.

### Method (b): SAT + DRAT (primary, certified) — `sat_pair.py`, `one_pair.sh`

Encoding (written from scratch). x(c,p) means "column c of B goes to coordinate p of A":
- **Bijection:** exactly-one per c and per p (ALO plus pairwise AMO).
- **Auxiliary variables:** y(u,c) <-> OR_{p in supp u} x(c,p) for each word u of A with wt <= 13. Both
  directions are encoded.
- **MI clauses:** for every nonzero u in A and v in B with wt(u)+wt(v) <= 21, the clause
  OR_{c in supp v} y(u,c). In words, pi(supp v) meets supp u. Pairs with wt(u)+wt(v) >= 22 meet
  automatically, and words of weight >= 14 never matter, since d = 8 (14 + 8 > 21). So these clauses are
  **exactly** the MI condition.
- **Implied clauses (redundant, they only help propagation):** for wt(u) = 8, MI forces the 8 B-columns
  at pi^{-1}(supp u) to have rank 8. Otherwise some nonzero v in B vanishes there, so v is disjoint
  from u. Rank 8 for 8 columns means no nonzero dual word f of B lies inside. So for every dual word f of
  B with wt(f) <= 8: OR_{c in supp f} ¬y(u,c). The same holds symmetrically with z(v,p) for wt-8 words v
  of B and dual words of A.
  - This is sound because it is a consequence of MI. The `--noimplied` flag drops it. A model count
    without these clauses was started but did not finish, and was stopped.
- **Symmetry clauses (lossless), using only Aut(A) acting on the left.**
  - Every automorphism from the swarm's `aut_groups.txt` is re-verified in `common.verified_aut` before
    use. Only a valid automorphism is needed for soundness, not group closure.
  - For B-columns c_0 = 0, c_1 = 1, ..., require pi(c_k) = min of its orbit under the pointwise stabiliser
    in Aut(A) of {pi(c_0), ..., pi(c_{k-1})}. The clause for prefix (p_0..p_{k-1}) is
    ¬x(c_0,p_0) ∨ ... ∨ ¬x(c_{k-1},p_{k-1}) ∨ OR_{r in reps} x(c_k, r).
  - **Why it is lossless:** if pi is MI then g∘pi is MI for every g in Aut(A), since g∘pi(B) is pi(B)
    relabelled by an automorphism of A. Starting from any MI pi, compose successively with g_0 in Aut(A),
    then g_1 in Stab(g_0 pi(c_0)), and so on. Each step keeps the earlier images fixed and moves pi(c_k)
    to its orbit minimum. The result satisfies every emitted clause.
  - The chain is truncated at 20,000 clauses. Truncation keeps it lossless: a clause is only emitted for
    a prefix whose shorter prefixes all have clauses. It was needed because B_2 > 0 codes have
    transposition automorphisms that keep the stabiliser non-trivial.
  - **Exact count check:** with the full chain, each left Aut(A)-orbit of MI bijections has exactly one
    canonical member.
- **Solving and checking.** Each pair is solved by CaDiCaL 1.9.5 (PySAT 1.9.dev24, already installed)
  with `with_proof=True`. The exact CNF is written to `cnf/pair_A_B.cnf.gz` and the DRAT proof to
  `cnf/pair_A_B.drat.gz`. Every proof is checked by `drat-trim`. A
  result counts as "DRAT-verified" only when drat-trim prints `s VERIFIED`. Early runs whose verdict line
  was lost to a `\r` parsing bug were re-checked (`drat_recheck.log`). All UNSAT proofs checked are
  VERIFIED, and none was NOT VERIFIED.
- **Trusted base:** the encoding above (about 60 lines in `build()`), the automorphism check, the
  symmetry argument, and drat-trim. CaDiCaL itself is not trusted.

### Method (a): exact search (second method, independent code) — `mi_search.cpp`

This is a backtracking search, in C++ and with no shared code, over pi: cols(B) -> positions(A).
- **Branching:** pick the B-column with the fewest candidate positions (MRV).
- **State:** for every word of weight <= 13 on either side, it keeps an F_2 basis of the partner columns
  placed so far.
- **Pruning (all of it sound, because nullity never decreases):**
  - Prune when nullity > wt - 8.
  - When a word is tight (nullity = wt - 8), its free coordinates may only take partner columns outside
    the current span. This is applied on both sides.
  - Prune when the free coordinates are fewer than the rank deficit.
  - Global Hall check on the union of domains.
- **Symmetry:** at each node, candidate positions are reduced to one per orbit of the pointwise
  stabiliser in Aut(A) of the positions already used. This is the same left-action argument as above,
  computed dynamically. The automorphisms are re-verified.
- **Witness check:** any SAT witness is re-checked by brute force over all 255 x 255 word pairs.

The two methods share only the code file and the swarm's automorphism lists, which both re-verify. They
share no solver or propagation code.

### Positive controls

| control | method | result |
|---|---|---|
| AG(2,3) self-pair (#4,#4) | SAT, full symmetry chain, all models enumerated | **7,776 models** = #MI bijections / 432. This matches 7,776 copies × 432 / 432 (swarm: 7,776 leaves; previous audit: 7,776 distinct copies) (`sat_count_AG.log`) |
| AG(2,3) self-pair | exact search, `count` mode | **7,776 canonical leaves** |
| AG(2,3) self-pair | SAT witness | MI re-check by brute force: True |
| F_{2^4} rank-9 codes [9,4,4], 3 pairs | SAT and search | SAT, witness MI re-checked (`sat_controls.log`) |
| F_{2^5} rank-13 codes [13,5,5], 3 pairs | SAT and search | SAT, witness MI re-checked |
| AES rank-24 decomposition codes [24,8,8], 3 pairs | SAT and search | SAT, witness MI re-checked |

Note: the F_16, F_32 and AES-24 control codes come from one real decomposition on common coordinates, so
the identity is a witness. They show that the encodings accept real MI pairs. The AG(2,3) count is the
non-trivial control: the model count matches exactly, so there is no false pruning by the symmetry
clauses, the implied clauses, or the search's propagation.

## Per-pair results

**Note:** this table is the phase-1 state, generated by `summarize.py`.
- The 5 rows shown as TIMEOUT/UNDECIDED, (6,6), (8,6), (8,8), (10,10) and (12,10), are closed with DRAT
  in phase 2.
- (10,6) and (10,8) also get DRAT certificates in phase 3.


File ids are as in `all_21_8_8_codes.txt`. "swarm" is the swarm's claimed outcome: every pair is UNSAT
except AG(2,3) × AG(2,3).

The swarm's per-pair methods (their C++ verifier, `their_cpp_run.log` in the parent folder) were: 15 pairs
by cov2/cov3, 62 by search, and 1 SAT. My code does not use cov2/cov3, so those 15 pairs were re-decided
from scratch. Times are wall-clock seconds on a shared machine.

"agree" is checked automatically. **No decided pair disagrees with the swarm.**

| file ids (A,B) | swarm verifier ids | swarm | SAT (CaDiCaL 1.9.5) | DRAT (drat-trim) | exact search | agree |
|---|---|---|---|---|---|---|
| 0,0 | #3,#3 | UNSAT | UNSAT (2.9s) | VERIFIED | TIMEOUT | yes |
| 0,1 | #3,#5 | UNSAT | UNSAT (2.6s) | VERIFIED | UNSAT (1744298 nodes, 34.80s) | yes |
| 2,0 | #2,#3 | UNSAT | UNSAT (8.2s) | VERIFIED | UNSAT (210764 nodes, 4.67s) | yes |
| 0,3 | #3,#9 | UNSAT | UNSAT (2.8s) | VERIFIED | UNSAT (2976945 nodes, 65.14s) | yes |
| 4,0 | #7,#3 | UNSAT | UNSAT (2.4s) | VERIFIED | UNSAT (1235693 nodes, 27.08s) | yes |
| 0,5 | #3,#8 | UNSAT | UNSAT (2.3s) | VERIFIED | UNSAT (280556 nodes, 4.21s) | yes |
| 0,6 | #3,#10 | UNSAT | UNSAT (711.0s) | VERIFIED | UNSAT (29701142 nodes, 609.85s) | yes |
| 7,0 | #1,#3 | UNSAT | UNSAT (5.9s) | VERIFIED | UNSAT (1855914 nodes, 38.77s) | yes |
| 8,0 | #12,#3 | UNSAT | UNSAT (389.6s) | VERIFIED | TIMEOUT | yes |
| 0,9 | #3,#11 | UNSAT | UNSAT (2.2s) | VERIFIED | UNSAT (608995 nodes, 9.68s) | yes |
| 10,0 | #6,#3 | UNSAT | UNSAT (20.0s) | VERIFIED | TIMEOUT | yes |
| 12,0 | #4,#3 | UNSAT | UNSAT (15.5s) | VERIFIED | UNSAT (9493854 nodes, 208.20s) | yes |
| 1,1 | #5,#5 | UNSAT | UNSAT (3.6s) | VERIFIED | TIMEOUT | yes |
| 2,1 | #2,#5 | UNSAT | UNSAT (8.4s) | VERIFIED | UNSAT (72066 nodes, 1.48s) | yes |
| 1,3 | #5,#9 | UNSAT | UNSAT (3.7s) | VERIFIED | UNSAT (13590828 nodes, 287.81s) | yes |
| 4,1 | #7,#5 | UNSAT | UNSAT (3.0s) | VERIFIED | UNSAT (808263 nodes, 16.61s) | yes |
| 1,5 | #5,#8 | UNSAT | UNSAT (3.2s) | VERIFIED | UNSAT (1432717 nodes, 22.18s) | yes |
| 6,1 | #10,#5 | UNSAT | UNSAT (222.7s) | VERIFIED | TIMEOUT | yes |
| 7,1 | #1,#5 | UNSAT | UNSAT (6.0s) | VERIFIED | UNSAT (259873 nodes, 5.15s) | yes |
| 8,1 | #12,#5 | UNSAT | UNSAT (332.4s) | VERIFIED | TIMEOUT | yes |
| 9,1 | #11,#5 | UNSAT | UNSAT (4.5s) | VERIFIED | TIMEOUT | yes |
| 10,1 | #6,#5 | UNSAT | UNSAT (26.5s) | VERIFIED | UNSAT (4652923 nodes, 107.44s) | yes |
| 12,1 | #4,#5 | UNSAT | UNSAT (18.1s) | VERIFIED | UNSAT (355095 nodes, 8.34s) | yes |
| 2,2 | #2,#2 | UNSAT | UNSAT (11.1s) | VERIFIED | UNSAT (69875 nodes, 1.37s) | yes |
| 2,3 | #2,#9 | UNSAT | UNSAT (11.1s) | VERIFIED | UNSAT (21481 nodes, 0.39s) | yes |
| 2,4 | #2,#7 | UNSAT | UNSAT (11.2s) | VERIFIED | UNSAT (20875 nodes, 0.35s) | yes |
| 2,5 | #2,#8 | UNSAT | UNSAT (11.1s) | VERIFIED | UNSAT (22597 nodes, 0.37s) | yes |
| 2,6 | #2,#10 | UNSAT | UNSAT (10.9s) | VERIFIED | UNSAT (1789700 nodes, 38.29s) | yes |
| 2,7 | #2,#1 | UNSAT | UNSAT (10.3s) | VERIFIED | UNSAT (2772226 nodes, 63.44s) | yes |
| 2,8 | #2,#12 | UNSAT | UNSAT (14.7s) | VERIFIED | UNSAT (10031829 nodes, 185.35s) | yes |
| 2,9 | #2,#11 | UNSAT | UNSAT (7.9s) | VERIFIED | UNSAT (17598 nodes, 0.25s) | yes |
| 10,2 | #6,#2 | UNSAT | UNSAT (20.0s) | VERIFIED | UNSAT (1899383 nodes, 44.19s) | yes |
| 12,2 | #4,#2 | UNSAT | UNSAT (14.3s) | VERIFIED | UNSAT (153610 nodes, 3.47s) | yes |
| 3,3 | #9,#9 | UNSAT | UNSAT (118.3s) | VERIFIED | TIMEOUT | yes |
| 4,3 | #7,#9 | UNSAT | UNSAT (3.5s) | VERIFIED | UNSAT (632194 nodes, 13.13s) | yes |
| 3,5 | #9,#8 | UNSAT | UNSAT (4.5s) | VERIFIED | UNSAT (9329375 nodes, 146.50s) | yes |
| 6,3 | #10,#9 | UNSAT | UNSAT (175.9s) | VERIFIED | - | yes |
| 7,3 | #1,#9 | UNSAT | UNSAT (7.3s) | VERIFIED | UNSAT (33478 nodes, 0.57s) | yes |
| 8,3 | #12,#9 | UNSAT | UNSAT (2787.3s) | VERIFIED | UNSAT (124265643 nodes, 3005.46s) | yes |
| 9,3 | #11,#9 | UNSAT | UNSAT (175.2s) | VERIFIED | TIMEOUT | yes |
| 10,3 | #6,#9 | UNSAT | UNSAT (21.1s) | VERIFIED | UNSAT (3113598 nodes, 74.69s) | yes |
| 12,3 | #4,#9 | UNSAT | UNSAT (16.0s) | VERIFIED | UNSAT (530523 nodes, 13.13s) | yes |
| 4,4 | #7,#7 | SAT | SAT (2.6s) | - | SAT (544 nodes, 0.01s) | yes |
| 4,5 | #7,#8 | UNSAT | UNSAT (4.1s) | VERIFIED | UNSAT (195602 nodes, 3.20s) | yes |
| 4,6 | #7,#10 | UNSAT | UNSAT (26.5s) | VERIFIED | TIMEOUT | yes |
| 7,4 | #1,#7 | UNSAT | UNSAT (6.2s) | VERIFIED | UNSAT (34976 nodes, 0.56s) | yes |
| 4,8 | #7,#12 | UNSAT | UNSAT (12.2s) | VERIFIED | TIMEOUT | yes |
| 4,9 | #7,#11 | UNSAT | UNSAT (4.0s) | VERIFIED | UNSAT (194090 nodes, 3.04s) | yes |
| 10,4 | #6,#7 | UNSAT | UNSAT (21.4s) | VERIFIED | UNSAT (47817 nodes, 0.91s) | yes |
| 12,4 | #4,#7 | UNSAT | UNSAT (15.7s) | VERIFIED | UNSAT (21788 nodes, 0.39s) | yes |
| 5,5 | #8,#8 | UNSAT | UNSAT (14.3s) | VERIFIED | UNSAT (8044539 nodes, 127.22s) | yes |
| 6,5 | #10,#8 | UNSAT | UNSAT (38.4s) | VERIFIED | TIMEOUT | yes |
| 7,5 | #1,#8 | UNSAT | UNSAT (6.5s) | VERIFIED | UNSAT (44734 nodes, 0.71s) | yes |
| 8,5 | #12,#8 | UNSAT | UNSAT (231.0s) | VERIFIED | UNSAT (10808880 nodes, 209.17s) | yes |
| 9,5 | #11,#8 | UNSAT | UNSAT (6.0s) | VERIFIED | UNSAT (2820665 nodes, 42.92s) | yes |
| 10,5 | #6,#8 | UNSAT | UNSAT (26.4s) | VERIFIED | UNSAT (385884 nodes, 7.34s) | yes |
| 12,5 | #4,#8 | UNSAT | UNSAT (16.9s) | VERIFIED | UNSAT (90183 nodes, 1.68s) | yes |
| 6,6 | #10,#10 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | TIMEOUT | yes |
| 7,6 | #1,#10 | UNSAT | UNSAT (7.1s) | VERIFIED | UNSAT (7370058 nodes, 153.96s) | yes |
| 8,6 | #12,#10 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | TIMEOUT | yes |
| 6,9 | #10,#11 | UNSAT | UNSAT (609.8s) | VERIFIED | TIMEOUT | yes |
| 10,6 | #6,#10 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | UNSAT (46820310 nodes, 1168.01s) | yes |
| 12,6 | #4,#10 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | UNSAT (7799999 nodes, 185.54s) | yes |
| 7,7 | #1,#1 | UNSAT | UNSAT (6.1s) | VERIFIED | TIMEOUT | yes |
| 7,8 | #1,#12 | UNSAT | UNSAT (11.1s) | VERIFIED | TIMEOUT | yes |
| 7,9 | #1,#11 | UNSAT | UNSAT (6.2s) | VERIFIED | UNSAT (34792 nodes, 0.48s) | yes |
| 10,7 | #6,#1 | UNSAT | UNSAT (21.6s) | VERIFIED | TIMEOUT | yes |
| 12,7 | #4,#1 | UNSAT | UNSAT (15.6s) | VERIFIED | TIMEOUT | yes |
| 8,8 | #12,#12 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | TIMEOUT | yes |
| 8,9 | #12,#11 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | UNSAT (57432793 nodes, 1092.07s) | yes |
| 10,8 | #6,#12 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | UNSAT (107440021 nodes, 2220.91s) | yes |
| 12,8 | #4,#12 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | UNSAT (20298891 nodes, 397.80s) | yes |
| 9,9 | #11,#11 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | UNSAT (87538056 nodes, 1499.32s) | yes |
| 10,9 | #6,#11 | UNSAT | UNSAT (19.7s) | VERIFIED | UNSAT (2946703 nodes, 56.24s) | yes |
| 12,9 | #4,#11 | UNSAT | UNSAT (13.8s) | VERIFIED | UNSAT (90228 nodes, 1.66s) | yes |
| 10,10 | #6,#6 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | TIMEOUT | yes |
| 12,10 | #4,#6 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | TIMEOUT | yes |
| 12,12 | #4,#4 | UNSAT | TIMEOUT_OR_ERROR (Nones) | - | UNSAT (88836071 nodes, 2188.37s) | yes |
| 0,11 | #3,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (2.3s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 1,11 | #5,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (2.9s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 2,11 | #2,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (8.1s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 3,11 | #9,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (2.1s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 4,11 | #7,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (2.4s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 5,11 | #8,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (1.6s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 6,11 | #10,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (6.1s) | VERIFIED | TIMEOUT | yes |
| 7,11 | #1,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (5.9s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 8,11 | #12,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (7.8s) | VERIFIED | TIMEOUT | yes |
| 9,11 | #11,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (3.2s) | VERIFIED | UNSAT (1 nodes, 0.00s) | yes |
| 10,11 | #6,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (21.7s) | VERIFIED | UNSAT (3624475 nodes, 90.88s) | yes |
| 12,11 | #4,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (16.8s) | VERIFIED | UNSAT (4832658 nodes, 119.52s) | yes |
| 11,11 | #0,#0 | UNSAT (via [20,12,5] argument, Step 1) | UNSAT (7.3s) | VERIFIED | TIMEOUT | yes |

78 B1=0 pairs: {'DRAT-only': 18, 'both': 47, 'SAT(both)': 1, 'UNDECIDED': 5, 'search-only': 7}
undecided: [(6, 6), (8, 6), (8, 8), (10, 10), (12, 10)]

13 pairs with #11: {'both': 10, 'DRAT-only': 3}
undecided: []


## Phase 1 history (before phase 2): the 5 pairs that were open

After phase 1 these were open: (6,6), (8,6), (8,8), (10,10), (12,10). These are swarm verifier IDs (#10,#10), (#12,#10), (#12,#12),
(#6,#6) and (#4,#6). All of them are pairs of odd C20+1 codes.

What timed out on these pairs:
- SAT + DRAT timed out at 3,000 s.
- Exact search timed out at 3,600 s for (6,6), (8,6) and (8,8), and at 2,400 s for (10,10) and (12,10).
- Two cube-and-conquer variants were too slow:
  - `cube_pair.py` splits on the images of two B-columns, giving 420 exhaustive cubes. Single cubes were
    still not solved after 20 min.
  - `cube_search_sat.py` uses cubes = the depth-4 frontier of the exact search (1,233 cubes for (6,6)).
    Each cube took about 60 s and produced a DRAT proof of about 30 MB (gzipped), which projects to about
    3 h and 30 GB per pair.
  - Both were stopped. No verdict depends on them.

Suggested next step for these pairs:
- Branch first on pi(c_B), the image of B's special coordinate (the coordinate in no weight-8 word). If
  pi(c_B) = c_A, the case reduces to the C20 / codim-1 lemma (Step 3), which could be re-checked
  independently with the same SAT encoding on 20 coordinates.
- Use double-sided symmetry (Stab_A(c_A) × Stab_B(c_B)) in the other branches.
- Each branch could then be DRAT-certified with the same encoding.
- With 8-14 cores this should fit in a few hours. The swarm's own solver needs under a minute per pair
  this way.

## Phase 2: the 5 open odd-odd pairs, closed by branching on the special coordinate

Scripts: `branch_pair.py`, `mi_search.cpp` (built as `mi_search_branch`), `iso.cpp`, `mi_lemma.cpp`
(built as `mi_lemma` and `mi_lemma_cubes`), `cube_lemma_sat.py`, `merge_cubes.py`.
Logs: `lemma_all.log`, `lemma_swap*.log`, `lemma_C20.log`, `lemma_search.log`, `hcube_lemma_*.log`,
`branch_AG_control.log`, `iso_*.log`, `iso_check.log`.
Proofs: `branches/*.cnf.gz` and `branches/*.drat.gz` for single branches;
`hcubes/lemma_C20_E*/{base.cnf.gz, cubes_d5*.txt, c<i>.drat.gz}` for the cubed instances.
A cube CNF is `base.cnf` plus one unit clause per entry `c:p` of its line in `cubes_d5.txt`.

### Facts used (all re-checked here)

**Special coordinates.** File codes #6, #8 and #10 each have exactly one coordinate that lies in no
weight-8 word: coordinate 20, with column e_8. Every automorphism fixes it. Code #12 has two such
coordinates, {13, 20}, with identical columns.

**Arguments.** pi maps B-columns to A-positions, and s is B's special coordinate.

1. **Branch on p = pi(s).** If pi is MI then g∘pi is MI for every g in Aut(A). So p can be restricted to
   the minima of the Aut(A)-orbits on positions:
   - (6,6): {0, 11, 13, 20}
   - (8,6) and (8,8): {0, 11, 20}
   - (10,10): {0, 10, 20}
   - (12,10): {0, 12, 13}

   This is lossless.

2. **Reduce a branch to 20 coordinates (valid for every p, not only the special one).** Let
   B_even = {v in B : v_s = 0}, which has codimension 1 because column s is non-zero.
   - If pi(s) = p, then pi(v) vanishes at p for every v in B_even.
   - So if (A, pi(B)) is MI, then A' = A punctured at p ([20,8], 8-dimensional since d >= 8) and
     E = B_even punctured at s ([20,7]) are MI under the induced bijection.
   - Hence "the 20-coordinate instance (A', E) is not MI for any bijection" refutes branch p.
   - For p = s_A = 20 this is exactly the swarm's C20/codim-1 lemma (Step 3). It is re-proved here from
     scratch, for the specific E of each pair.

3. **Encoding for unequal dimensions.**
   - This uses the same `sat_pair.build`. The implied rank clauses were generalised: a word u of A with
     wt(u) = dim B must see independent B-columns, and a word v of B with wt(v) = dim A must see
     independent A-columns.
   - For the 21-coordinate pairs (dims 8 = 8) the CNF is unchanged. `sat_pair_v1_used_for_91_pairs.py`
     is kept, and the AG count is re-run as 7,776.

4. **Symmetry inside a 20-coordinate instance.** Either orientation is allowed, because MI is symmetric:
   - Left chain from the restrictions to the 20 coordinates of Stab_{Aut(A)}(p). Each restriction is
     re-verified as an automorphism of A'.
   - Or (`--swap`) the left chain on E from the restrictions of Stab_{Aut(B)}(s). Each is re-verified as
     an automorphism of E.

   Both use the lossless chain argument from method (b).

5. **Aut(C20) and the equivalence argument.**
   - My own `iso.cpp` (backtracking, every complete permutation checked exactly on the generators) finds
     **|Aut(A'_6)| = 23,040** for A'_6 = #6 punctured at 20. This independently matches the swarm's number.
   - It also finds explicit σ with σ(A'_8) = A'_6 and σ(A'_10) = A'_6. These are re-verified in Python
     (`iso_check.log`).
   - **Equivalence argument:** if σ(X) = X', then (X, pi(E)) is MI iff (X', σ∘pi(E)) is MI. σ just
     relabels the common coordinates, and supports and their intersections are carried along.
   - So the special branches of (8,6), (8,8) and (10,10) are equivalent to the instances (A'_6, E_6),
     (A'_6, E_8) and (A'_6, E_10). The special branches of (6,6) and (8,6) are the same instance, solved
     once.
   - These three "C20/E" instances use the full group of order 23,040 (left chain).

6. **Cubes for the C20/E instances.**
   - `mi_lemma_cubes` runs the exact search (rank and nullity propagation, lossless left orbit pruning
     with Aut(A')) to depth 5 and prints the surviving partial maps: 95, 95 and 87 cubes.
   - Every MI bijection has an Aut(A')-image extending one printed cube, so "all cubes UNSAT" refutes the
     instance.
   - Each cube CNF is the plain encoding with **no** symmetry clauses, plus the cube's unit clauses. It is
     solved by CaDiCaL 1.9.5 and its DRAT proof is checked by drat-trim.
   - The cube runs were split into parts and restarted. Proofs left by interrupted runs were re-checked
     by drat-trim, not re-solved. `merge_cubes.py` counts a cube only when a log line reports
     `DRAT=VERIFIED`, and checks that all cube files of an instance are byte-identical.

### Positive controls for phase 2

- **AG(2,3) self-pair, two-sided scheme** (`branch_pair.py branches 4 4 0`, `branch_AG_control.log`):
  - The scheme uses a left Aut(A) branch on pi(0), then a right Stab_{Aut(B)}(0) choice of
    pi^{-1}(q0), then a left Stab_A(p, q0) chain.
  - Enumerating all models and expanding them by Aut(A) gives **7,776 distinct MI copies**, the full
    known set.
  - The exact search in branch mode gives 7,776 leaves in branch p=0 and 0 in branch p=3.
- **20-coordinate reduction on AG(2,3)** (branch p=0, s=0): SAT in both SAT and exact search
  (`lemma_all.log`, `LEMMASEARCH lemma_inst_AG.txt`). This shows that the reduction and the
  unequal-dimension encoding accept real solutions.

### Phase 2 results per pair (file ids; swarm verifier ids in brackets)

| pair (file ids) [swarm ids] | branch p = pi(s), s = 20 | how refuted | certificate | exact search |
|---|---|---|---|---|
| (6,6) [#10,#10] | 0 | 20-coord reduction, left Stab_A(0) | DRAT VERIFIED (118.8 s) | - |
| | 11 | 20-coord, left Stab_A(11) | DRAT VERIFIED (0.1 s) | - |
| | 13 | 20-coord, swap (Aut(E)) | DRAT VERIFIED (909.9 s) | - |
| | 20 (special) | C20/E6 instance, Aut(C20) order 23,040 | 95/95 cubes DRAT VERIFIED | UNSAT (15.1M nodes, 188 s) |
| (8,6) [#12,#10] | 0 | 20-coord, swap | DRAT VERIFIED (305.8 s) | - |
| | 11 | 20-coord, swap | DRAT VERIFIED (1,951 s) | - |
| | 20 (special) | equivalent via verified σ: A'_8 -> A'_6 to the C20/E6 instance | same 95 cubes | same search |
| (8,8) [#12,#12] | 0 | 20-coord, swap | DRAT VERIFIED (1,528 s) | - |
| | 11 | 20-coord, swap | DRAT VERIFIED (1,737 s) | - |
| | 20 (special) | via σ: C20/E8 instance | 95/95 cubes DRAT VERIFIED | UNSAT (14.0M nodes, 210 s) |
| (10,10) [#6,#6] | 0 | 20-coord, left | DRAT VERIFIED (0.1 s) | - |
| | 10 | 20-coord, left | DRAT VERIFIED (0.1 s) | - |
| | 20 (special) | via σ: A'_10 -> A'_6, C20/E10 instance | 87/87 cubes DRAT VERIFIED | UNSAT (20.8M nodes, 358 s) |
| (12,10) [#4,#6] | 0 | 20-coord, left | DRAT VERIFIED (0.1 s) | - |
| | 12 | 20-coord, left | DRAT VERIFIED (0.1 s) | - |
| | 13 (one of the 2 special coords of #12) | 20-coord, swap | DRAT VERIFIED (2,456 s) | - |

**All 5 previously open pairs are now UNSAT with DRAT certificates for every branch.** The branch sets are
the complete Aut(A)-orbit representatives listed in argument 1. The exact search independently confirms
the three special-coordinate C20/E instances. The non-special branches are DRAT only.

Deviation from the requested plan: the non-special branches were closed by the 20-coordinate
reduction (argument 2) with one-sided symmetry, not by 21-coordinate CNFs with two-sided symmetry. The
reduction is valid for every branch, its CNFs were far smaller, and most closed in 0.1-2,500 s. The
two-sided 21-coordinate scheme is implemented (`branch_pair.py branches`) and passes the AG(2,3)
control, but it was not needed for any verdict.

The exact search on the non-special 20-coordinate branches timed out (1,200 s on (6,6) p=0 and p=11),
so those branches are certified by DRAT only. The special branches (the three C20/E instances) are
certified by **both** DRAT (cubes) and the exact search (`lemma_search.log`: 15.1M, 14.0M and 20.8M
nodes, all UNSAT).


## Phase 3 (optional): DRAT upgrades for the 7 search-only pairs

Method: the same 20-coordinate branch reduction (`lemma_all2.log`). It uses s = 20 for odd B, and s = 0
for (9,9). The reduction is valid for any non-zero column s. The left chain uses Stab_A(p). Each job had
a 2,400 s limit, and no new runs were started.

| pair | branches DRAT VERIFIED | branches timed out | status |
|---|---|---|---|
| (10,6) | p=0 (0.1 s), p=10 (0.1 s); p=20 is equivalent via σ: A'_10 -> A'_6 to the certified C20/E6 instance | - | **upgraded to DRAT and search** |
| (10,8) | p=0 (0.7 s), p=10 (368 s); p=20 is equivalent via σ to the certified C20/E8 instance | - | **upgraded to DRAT and search** |
| (12,6) | p=0, p=12 (0.1 s each) | p=13 | search only |
| (12,8) | p=0, p=12 (0.1 s each) | p=13 | search only |
| (12,12) | p=0 (875 s) | p=12, p=13 | search only |
| (9,8) | - | p=0, p=11, p=16 | search only |
| (9,9) | - | p=0, p=11, p=16 | search only |

## Files

- `common.py`: I/O and automorphism verification.
- `sat_pair.py`: the CNF encoding and solver driver.
- `one_pair.sh`: solve, write CNF and proof, run drat-trim, gzip.
- `pairlist.txt`: the 91 oriented pairs.
- `sat_all.log`, `drat_recheck.log`: SAT and DRAT results per pair.
- `cnf/`: `pair_A_B.cnf.gz` and `pair_A_B.drat.gz` for every DRAT-verified pair.
- `sat_count_AG.log`, `sat_controls.log`: the controls.
- `mi_search.cpp`: binaries `mi_search` and `mi_search_cubes`.
- `search_all.log` (300 s limit), `search_hard.log` (3,600 s limit), `search_hard2.log` (2,400 s limit).
- Phase 2 and 3 scripts:
  - `branch_pair.py`: branch, 20-coordinate reduction (`lemma`) and two-sided AG control (`branches`).
  - `iso.cpp`: automorphisms and isomorphisms. Outputs: `aut_C20_from6.txt` (23,040 perms),
    `iso_8_to_6.txt`, `iso_10_to_6.txt`, `iso_check.log`.
  - `mi_lemma.cpp`: exact search for unequal dimensions, plus cube mode.
  - `cube_lemma_sat.py`, `merge_cubes.py`: cube runs and their merge.
  - `lemma_inst_*.txt`, `aut_stab_*.txt`: the 20-coordinate instances.
- Phase 2 and 3 logs: `lemma_all.log`, `lemma_all2.log`, `lemma_swap.log`, `lemma_swap2.log`,
  `lemma_C20.log`, `lemma_search.log`, `hcube_lemma_*.log`, `branch_AG_control.log`.
- Phase 2 and 3 proofs: `branches/` and `hcubes/lemma_C20_E*/`. All proofs are gzipped. Nothing was
  deleted.
- `cube_pair.py`, `cube_search_sat.py`: phase-1 cube-and-conquer attempts, abandoned as too slow. Their partial
  artefacts are in `cubes/` and `hcubes/`. They are not used for any verdict.
- `summarize.py`: builds the table.
