# E(63) = 112 and E(64) = 115: the whole argument in one text

State 24 Dec 2026, 01:26 UTC. **Proved, by a computer-assisted proof.** All inputs and all 31 splits are pinned in g8-d's chain, commit b239a0a4, and confirmed by a run without any cache (log `g8-chain/logs/nocache_b239a0a4.txt`, 66d8abd2): 182 of 182 table cells, 0 defects, 42826 of 42826 CNF hashes regenerated and equal;
the 37 CNFs of the last pair of (31,32) are extra (66494 CNF records in all, 37 more than in the run on 39e92db8). Every check named in section 5 is done.
All checks are by threads of one campaign; no person outside it has read the proof. Section 6 says what must be trusted.

## 1. Statement
A graph here is simple and bipartite. E(N) is the largest number of edges of a bipartite graph with N vertices and no cycle of length 4 or 6 (so girth at least 8). ex(m,n) is the same with sides of m and n vertices.

**Theorem.** E(63) = 112 and E(64) = 115.

**Known before.** Both values are listed as best known by Afzaly and McKay (https://users.cecs.anu.edu.au/~bdm/data/extremal.html: "at least" 112 and 115, 93 and 5 graphs, exact values up to 62 vertices); they write that they did not prove that more edges are impossible. So the values and the graphs are theirs; what is new here, as far as
known, is the upper bound. A literature search outside this thread (coordinator, `coordinator-checks/order63/PROFILES_review.md`, report 1, branch claude/stoic-pasteur-l7fg7w 5512a2a) found no proof of either upper bound and no table that covers these sizes; "not found" is no proof of absence.
ex(25,34) <= 102 and ex(26,36) <= 109 would follow from Afzaly and McKay's lists for 59 and 62 vertices if those lists are complete, which they believe but do not claim to have proved; here both are proved without them.

## 2. Lower bounds
`graph_31_32_112.txt` and `graph_32_32_115.txt`: explicit graphs with sides 31, 32 and 112 edges, and sides 32, 32 and 115 edges, taken from the Afzaly-McKay files. `python3 check_graphs.py` checks sizes, number of edges, no C4 and no C6.

## 3. Upper bounds: the reduction
**Lemma 0.** ex(m,n) <= n + floor(m^2/4). *Proof.* Call the m vertices rows and the n vertices columns. For each column of degree d >= 1 draw a star with d-1 edges on its d rows. This gives a graph H on the rows. Two rows have at most one common column (no C4), so stars of different columns share no edge.
H has no triangle: a star has none; if two sides ab, ac came from the star of one column c1 and bc from another column, then b and c would have two common columns; if the three sides came from three columns, those and a, b, c would form a C6. By Mantel's theorem H has at most m^2/4 edges, and
the number of edges of the graph is at most n + (number of edges of H). []

**Lemma 1 (deletion).** A graph with sides m, n and e edges has a vertex of degree at most floor(e/m) on the side of size m. So if e - floor(e/m) > ex(m-1,n), no such graph exists. The same for the other side.

**Claim A.** For m + n = 63, ex(m,n) <= 112. **Then E(63) <= 112.**
**Claim B.** E(64) <= 115. *Proof from Claim A.* A graph with 116 edges on 64 vertices has average degree 3.625, so a vertex of degree at most 3. Without it at least 113 edges are left on 63 vertices, against Claim A. (A graph with more than 116 edges contains one with 116.) []

**Proof of Claim A.** Let m <= n. There are 31 splits.

| split | bound | how | from |
|---|---|---|---|
| m = 1 to 24 (24 splits) | at most 110 | Lemmas 0 and 1 | pinned bounds of the table (section 4) |
| (25,38) | 112 | Lemma 1, four deletions | ex(25,34) <= 102 |
| (26,37) | 112 | Lemma 1 | ex(26,36) <= 109 |
| (27,36) | 112 | counting by hand, `PROFILES.md`; second proof: LP, 49 pairs, no SAT (`lp_counting/`) | ex(26,36) <= 109, ex(27,35) <= 110; LP: 75 bounds |
| (28,35) | 112 | LP: all 43384 pairs at 113 edges, no SAT (`lp_counting/`); other proof: counting leaves one profile, 9 CNFs (`PROFILES.md`) | LP: 79 bounds; counting: 169 |
| (29,34) | 112 | LP: all 79968 pairs of degree sequences at 113 edges, no SAT | 78 bounds |
| (30,33) | 112 | LP: 169424 of 169425 pairs at 113 edges; the last by SAT and LP | 79 bounds |
| (31,32) | 112 | LP: 186218 of 186219 pairs at 113 edges; the last by 37 CNFs and LP | 77 bounds |

`theorem/check_chain.py` computes the bound of every split and checks that no result uses a bound that was not derived before it (log: `theorem/check_chain_log.txt`, CHAIN COMPLETE). It checks the logic only, no certificate.

**What an LP proof is.** All pairs (row degrees, column degrees) that pass the deletion bounds are listed. For each pair, every vertex has a type (its degree and the degrees around its neighbours); the numbers of vertices of each type satisfy linear equations and inequalities. An integer vector (Farkas certificate) shows
that they have no solution. Checking it needs only integer arithmetic. Where a pair survives, single types are refuted by SAT: CaDiCaL writes an LRAT proof, the verified checker `cake_lpr` accepts it ("s VERIFIED UNSAT"). Method and proofs: thread zar, `g8-hard/README.md`; live types: g10-c, `LIVEGEN.md`.

## 4. Inputs
**4.1 Pinned.** `theorem/inputs/pinned_7391628c.csv`: g8-d's `status.csv` of commit 7391628c, column `strict_bound`: proved upper bounds for all 182 cells of the campaign's table, each resting only on files that a referee has read and pinned by sha256; which file, which report: `g8-chain/refereed.csv` and `g8-chain/derivation.csv` there.
172 of the 182 equal the table value, among them (26,29) <= 93. By that chain's own description no bound is taken from the published Afzaly-McKay lists. Pinned outside the table: (15,21) <= 53 (g8-b), (22,26) <= 78, (23,25) <= 78, (25,34) <= 102, (26,36) <= 109.

**4.2 Pinned later, at 39e92db8 (22:35 UTC; confirmed without a cache, 1fb3e962).** With `python3 theorem/check_chain.py pinned_39e92db8.csv` the chain starts from that commit and is complete too. In this order; each needs only 4.1 and the lines before it (checked by `check_chain.py`, one input list per line in `theorem/inputs/`).

| bound | proof | where, commit | inputs |
|---|---|---|---|
| (26,30) <= 95 | 4235 pairs at 96: LP, two pairs with 74 SAT types, three by the split of the size-4 columns | g8-b `assembly/`, g8-e `lp_26_30/`, `col4/` | 58; five are enough: (19,25) 69, (23,28) 84, (24,27) 84, (25,30) 93, (26,29) 93, with deletion (g8-b `minimal/README.md`, 793bfade) |
| (28,30) <= 100 | 16632 pairs at 101: LP; 5 pairs with 127 SAT types; one pair 184 steps, 53 CNFs | here `../lp_28_30/`, g8-c 43208db | 62 |
| (29,29) <= 100 | 18225 pairs at 101: LP; 8 pairs (5 up to transposition) by live types | g10-c 54342d58 `live_29_29/`; pair 4 and 7: g10-a 8158b949 `g8_29_29/` | 59 |
| (27,35) <= 110 | counting by hand; second proof: LP, 33 pairs at 111, no SAT | `PROFILES.md`; `lp_counting/` | 60; LP 73 |
| (28,34) <= 110 | counting; second proof: LP, 30 pairs at 111, no SAT | `PROFILES.md`, `../outer/implications63.jsonl`; audit `theorem63/lp_28_34/`, 5326bc7c | 65; LP 65 |
| (29,31) <= 105 | 49490 pairs at 106: LP, no SAT | g10-c 47d05f3 | 66 |
| (30,30) <= 105 | 53361 pairs at 106: LP; the last by 8 CNFs and a count | `lp3030/`, ca3fce36 | 66 |
| (29,32) <= 107 | 60984 pairs at 108: LP, 74 SAT types | zar `g8-hard/`, 9d4696dd | 71 |
| (31,31) <= 110 | counting and SAT; second proof: 148225 pairs at 111 by LP, no SAT | `../implications.jsonl`; `lp3131/`, df4d7ae0 | 110 |

**On the lists.** For (29,34), (30,33), (31,32) and (31,31) the lists in `theorem/inputs/` are shorter than the ones under which the audit thread checked the certificates (78, 79, 77, 110 against 79, 184, 184, 182). This does no harm: for all twelve LP cells the audit thread tested that every bound its checker used for a pair (a,b) inside the cell
is at least as large as what the chain has proved before that step (`audit/theorem63/REPORT.md`, 5326bc7c). The list of (31,31) is that of its first proof (counting and SAT); the LP proof uses `lp3131/inputs.csv`.

(27,33) <= 105, (28,33) <= 108, (28,29) <= 98, (28,32) <= 105, (29,30) <= 103 and others are pinned (in 4.1), by proofs from proved bounds only.

## 5. Outside checks
"Outside" means: not by the thread that made the proof. As found on the branches at 21:38 UTC. "[C]" = claude/stoic-pasteur-l7fg7w, `research/campaign/coordinator-checks/order63/` (5512a2a; `PROFILES_review.md` final at 3ecc4a4).

**Reading of this text from beginning to end:** audit thread, `audit/theorem63/REPORT.md` (16c495c8): **PASS, no error found.** Lemma 0, Lemma 1, Claim B, the hand proofs, the 24 small splits, the order of the inputs (own program `chain63.py`), both graphs, and all LP cells of sections 3 and 4 against its own lists.
**Not covered by that reading, as it states itself:** the SAT proofs were not checked again there (the verdicts are those of the ledgers and of the second runs below); the five pairs of (28,30) with 127 SAT types were checked by g8-d, not by the audit thread; the enumeration of `PROFILES.md` was not checked; the literature search was not repeated.

| result | certificates and coverage | SAT steps on a second machine |
|---|---|---|
| (26,30) | audit 2f76cb37: final assembly PASS; g8-d `REPORT_26_29.md`: complete | 74 types: g8-d 31e58baf; the three splits: see g8-d's report |
| (28,30) | g8-d `REPORT_28_30.md`: PASS | all: 127 of 127 (g10-d 154cf24), 53 of 53 (g10-c, g8-c) |
| (29,29) | audit: 18217 LP certificates PASS; replays of pairs 0, 1, 3, 4 PASS (`MAXROOT.md`, 8422256b, cdee97b6); pair 0 and 3 replayed here too, every CNF of pair 3 solved again with the audit's second encoder; pair 7: replayed here with g10-a's `final7.py` (52 base steps, 26 cases, 44 LP steps, every CNF hash made again, not solved again): PAIR PASS; the audit thread replayed pair 7 with its own program `subvown.py`: PASS, and read `SUBV.md`, `subv.py` and the late changes of `final7.py`: sound (`MAXROOT.md`, 6d0e3d8a) | pair 0: audit; pair 1: 9 of 9 (g8-c 27b46446); pair 3: 3 of 3 (coordinator ac99b503); pair 4: 65 of 65 (g8-b 5bbd6a76); pairs 1 and 4 compared here hash by hash with the first run. Pair 7: 69 of 69 CNFs, each on a machine other than its first (`../second_runs/pair7_29_29/README.md`: c4star 25271bd2, g10-a 549f6736, one here) |
| (27,35), (27,36) | LP proofs: audit, 33 of 33 and 49 of 49 certificates PASS (16c495c8). Hand proofs: read by the audit thread and by the outside review of `PROFILES.md` ([C] `PROFILES_review.md`), no error found | none |
| (28,34) | own referee program: clean; outside enumeration: 0 profiles; **second proof by another method** (audit 5326bc7c, `audit/theorem63/lp_28_34/`): all 30 pairs of degree sequences at 111 edges have an integer star certificate | none |
| (28,35) | LP proof: audit, 43384 of 43384 certificates PASS, and all pairs closed again with certificates of its own prover (16c495c8). Counting proof: own referee program clean; outside enumeration: exactly the one profile, refuted again with an encoder written without opening `penc.py` | LP: none needed; counting: 9 of 9 CNFs equal ([C] `recert_28_35_all9.log`) |
| (29,31) | audit and g8-d: PASS | none |
| (30,30) | audit: PASS; last pair closed by three different routes (here, zar, audit) | zar's one-row route repeated here; the 8 CNFs: at zar |
| (29,32) | audit and g8-d: PASS for LP, coverage, caps | all rows, hashes equal: zar and c4star repeated each other's (g8-d `REPORT_29_32.md`, update 20:10; c4star cb694169, zar 2ea0166) |
| (31,31) | audit 9f51c6a4: LP route PASS, no SAT needed | none needed; first route: all its proofs repeated outside |
| (29,34) | audit: PASS twice, the second time with (29,29) <= 101 | none |
| (30,33) | audit: PASS | last pair closed by three routes (here, zar, audit); zar's repeated here |
| (31,32) | audit: LP PASS, last pair replay PASS | 37 of 37 equal (audit) |
| (25,34), (26,36) | g8-d, audit: PASS, pinned | the one CNF of (25,34): g8-d, g10-d |
| lower bounds | `check_graphs.py`; two outside readers with own code: both graphs, girth 8, 112 and 115 edges ([C] `graphs_check.txt`; audit `theorem63/graphs63_log.txt`) | none |

**Open:** nothing within the campaign. (29,34), (30,33), (31,32) were pinned last (b239a0a4); their certificates pass at g8-d (79968, 169425 and 186218 pairs, `g8-d/lp-referee/REPORT_ORDER63.md`) and at the audit thread.
The theorem does not rest on `PROFILES.md`: each of the four counting cells and (31,31) has a proof by LP certificates alone. The outside review of that text is finished as well (3ecc4a4): four readers and a critic, no error found.

## 6. What must be trusted
- The lemmas in the texts named above and the programs that list degree pairs, types and CNFs. For the LP cells the audit thread has written its own lists and its own integer check; for many leftover pairs there are two encoders.
- `cake_lpr` (its correctness proof is in HOL4/CakeML) for each SAT step. CaDiCaL need not be trusted. The LRAT proofs were streamed and not stored; their sha256 are in the ledgers.
- The LP solver need not be trusted: every certificate is checked in integers.

## 7. How to check
- `python3 theorem/check_chain.py`: the logic of sections 3 and 4 (a few seconds). `python3 check_graphs.py`: section 2.
- LP cells: `lp/audit.py m n e` or `audit_gaps.py`, with G8BOUNDS set to the input list (commands in `lp/README.md`, `lp3030/`, `lp3033/`, `lp3132/`, `lp3131/`); independent: the audit thread's `lp-referee/lpcheck2.py`.
- Last pair of (31,32): `lp3132/README.md`. Counting cells: `../referee/audit.py ../outer/implications63.jsonl`.
- The pinned bounds: g8-d's `g8-chain/chain.py`.
