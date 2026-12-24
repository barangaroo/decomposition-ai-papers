# E(63) = 90 and E(64) = 92: bipartite graphs of girth at least 10

State 24 Dec 2026. **Proved here, computer-assisted**: all 31 splits are closed and all inputs are proved cells. The last SAT step (root 208147) has two separate proofs (section 6). The audit thread's verdict: PASS (40099c78). All checks of the order-63 proof were made by threads of this campaign (outside reviewers read the method and the encoder earlier, at 729ac59, not this proof). Section 7 says what must be trusted.

## 1. Statement
Graphs are simple. E(N) is the largest number of edges of a bipartite graph with N vertices and no cycle of length 4, 6 or 8 (girth at least 10). ex(m,n) is the same with sides of m and n vertices.

**Claim.** E(63) = 90 and E(64) = 92.

**Known before.** N. Afzaly and B. McKay (https://users.cecs.anu.edu.au/~bdm/data/extremal.html) list 90 and 92 as lower bounds ("at least"), and exact values up to 62 vertices. New is the upper bound. A search of the
web and Zenodo on 23 Dec 2026 found no proof of it; that is no proof that none exists. No value and no list of Afzaly and McKay is used as an upper bound here.

## 2. Lower bounds
`witness_63_90.txt` and `witness_64_92.txt`: edge lists of two graphs published by Afzaly and McKay (first graph of their file for each order; originals in sparse6 as `.s6`).
`python3 order63/check_witness.py` (own decoder) checks order, edges, no double edge, bipartite, girth 10; networkx agrees.

## 3. Upper bounds: the reduction
**Lemma 1 (deletion).** A graph with sides m,n and e edges has a vertex of degree <= floor(e/m) on the side of size m. So e - floor(e/m) <= ex(m-1,n); the same for the other side.
**Lemma 2 (star bound).** ex(m,n) <= n + f4(m), f4(m) = the largest number of edges of a graph on m vertices without C3 and C4 (OEIS A006856; used for m <= 24, Garnick, Kwong and Lazebnik).
*Proof.* Draw on the rows, for each column of degree d >= 1, a star with d-1 edges on its d rows. Different columns give different edges (no C4), and a C3 or C4 in the result would give a cycle of length at most 8. QED

**Claim A.** For m+n = 63, ex(m,n) <= 90. **Then E(63) <= 90.**
**Claim B.** E(64) <= 92. *Proof from A.* A graph with 93 edges on 64 vertices has average degree below 3, so a vertex of degree <= 2; without it at least 91 edges are left on 63 vertices, against A. QED

| split | bound | how |
|---|---|---|
| (1,62) to (20,43) | at most 84 | Lemma 1, down to the ledger and the star bound |
| (21,42), (22,41) | 86, 88 | Lemma 2: 42+44, 41+47 |
| (23,40) | 90 | Lemma 1 from (22,40) <= 87 |
| (24,39), (25,38), (26,37), (27,36) | 90 | 91 edges: no live configuration remains. No SAT |
| (28,35) | 90 | 91 edges: 2 live configurations, integer LP certificate. No SAT |
| (29,34) | 90 | 91 edges: 5 SAT refutations, integer LP certificate |
| (30,33) | 90 | 91 edges: 100 SAT refutations, integer LP certificate |
| (31,32) | 90 | 91 edges: 724 SAT refutations, two-sided, integer LP certificate; see section 4 |

Method: `../README.md` (configurations, LP certificates, SAT eliminations). Files: `out/m_n_e91.json`; `../wide.py` makes them, `check.py` checks them with the unchanged `../referee_check.py` ((31,32): `check31.py`).
In steps: (28,32) <= 85 (no live configuration at 86 edges) gives (28,33) <= 87 and (28,34) <= 89 by Lemma 1; these are inputs of the splits from (28,35) on.

## 4. The last split, (31,32) at 91 edges
Rows are the side of 31 vertices. Two stages:
1. **One-sided.** 720 roots refuted by SAT (`state_31_32.json`; 81 of them by thread g10-b, some by g10-c). 21 row configurations stay live.
2. **Two-sided.** The column side (461178 configurations) is used as well (`../joint.py`): 13 row and 15 column configurations stay live. Four roots are refuted, 210661, 208401, 202139 and last 208147 (4159 s). Then 9 row and 15 column
   configurations are live, and an integer LP certificate shows that no graph can be built from them.

Record: `out/31_32_e91.json` (made by `assemble31.py` from `state_31_32.json` and `two_sided_steps.json`). `check31.py` enumerates both sides with the referee's program, rebuilds every live set and all 724 CNFs (hashes equal) and checks the
certificate: passed.

## 5. Inputs
Everything rests on the certified ledgers (`research/results/bipartite-girth10-rect`), Lemma 2, and proved cells: `../cells/` and these four (computed with `reads.py`; `assumed.json` lists two more that change nothing):

| bound | proof | state |
|---|---|---|
| ex(23,32) <= 75 | thread g10-a, `g10-a/combo_23_32` (not `exact_table.csv`, whose reason column names an Afzaly-McKay list) | counted (coordinator, FREEZE_V2) |
| ex(27,31) <= 81 | thread g10-e with parts by g10-a, g8-a and this thread | counted (coordinator, 3caf83b) |
| ex(27,28) <= 76 | threads g10-b, g10-d and others | counted (coordinator, 9b769689); all refutations on two machines (audit, 5eb4e6d0) |
| ex(29,30) <= 83 | thread g10-a and others | counted (coordinator, 9b769689) |

## 6. Outside checks
- Audit thread, `audit/g10-referee/ORDER63.md`: all 30 closed splits PASS with its own programs. All 105 SAT refutations of (29,34) and (30,33) were repeated on its machine (55f7ed78), all verified, all CNF hashes equal.
- (31,32): the audit thread's own program (`twostage3132.py`) confirms the reduction to root 208147, with its own integer certificate for the end. Second runs, on
  another machine than the first, are complete for all 720 refutations of stage 1 and for 210661, 208401, 202139: all verified, all CNF hashes equal (4f0cc6bc, `ledgers_31_32.txt`, `second_31_32_stage2.csv`).
- Root 208147, **second proof by cases** (thread g10-b with others, 922a6f17, `g10-b/order63/split_208147.json`): 1018 leaves of the CNF of `last_208147.spec` (live set without 210661, 208401, 202139, so not the CNF of the
  direct solve). Checked here with `split.check`: root hash, all leaf hashes, complete case tree. The audit thread and g10-e checked the cover too; every leaf was solved on two machines (counted by g10-b and by the audit).
- **Verdict of the audit thread, 24 Dec 2026 (40099c78): E(63) = 90 and E(64) = 92 PASS, no defect.** No step rests on one machine only. A second run of the direct solve of 208147 is still going on there and is extra.

## 7. What must be trusted
- `cake_lpr` (verified).
- One CNF encoder, `../enc.cpp` with `local.spec`, for almost all girth-10 cells: read by outside reviewers and in part by the audit thread, tested on real graphs.
- The enumeration of configurations, done by two programs that agree (`../local.py` and the C++ part of `../referee_check.py`) and by the audit thread's own.
- The lemmas of `../README.md`.
- Recorded verdicts: SAT proofs were checked when made and are not stored.
