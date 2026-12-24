# The cells that E(63) = 112 and E(64) = 115 still wait for

**Older state, kept for the record; the current one is in `THEOREM.md` (21:10 UTC: all computations finished).**

State 23 Dec 2026, 19:50 UTC. **All splits of 63 are closed as implications.** Bounds read by them and not proved at this moment:

| input | read by the splits | state |
|---|---|---|
| (26,29) <= 93 | (28,35), (29,34), (30,33), (31,32) | refutation at 94 running (zar, g8-b, g8-c, g8-e) |
| (26,30) <= 95 | the same | implication from (26,29) <= 93 |
| (28,30) <= 100 | (28,34), (28,35), (29,34), (30,33), (31,32) | old proof needs (26,29), (26,30); a new one from proved bounds is running: 16632 pairs, 5 left |
| (29,29) <= 100 | (30,33), (31,32) | 8 of 18225 pairs left (g10-c, g10-a) |
| (29,31) <= 105 | (29,34), (30,33), (31,32) | implication from (26,30), (28,30) |
| (29,32) <= 107 | (29,34), (30,33), (31,32) | implication from (26,29), (26,30), (28,30), (29,31) |
| (30,30) <= 105 | (30,33), (31,32) | implication from (26,29), (26,30), (28,30), (29,29) |
| (31,31) <= 110 | (31,32) | implication from these |

**Splits that read no open bound any more:** m <= 24, (25,38), (26,37), (27,36) (computed with the strict list plus today's gains).

Proved today without any open cell, so no longer in this list: (26,31) 98, (27,29) 96, (27,30) 98, (27,33) 105, (28,29) 98, (28,32) 105, (28,33) 108 (`../strict_counts/`, `../strict_lp/`; **outside check still missing**).

## Outside checks (as reported by the coordinator, 19:44 UTC)
| result | outside check |
|---|---|
| (29,34)@113 | audit thread, all 79968 certificates, twice (780dc8f; again with (29,29) <= 101): PASS |
| (30,30)@106 | audit thread PASS (6959245a), last pair closed a second time with its own encoder; zar: own LP run and a one-row closing, repeated here |
| (30,33)@113 | last pair closed by zar and by the audit thread separately; LP certificates: queued at the audit thread |
| (31,32)@113 | LP certificates queued at the audit thread; second run of the 37 CNFs under way there |
| (31,31)@111 | not yet; first route: 280 of 280 proofs of `../implications.jsonl` were repeated outside |
| (26,31) 98, (27,33) 105 | g8-d, by its own LP certificates |
| (27,29) 96, (27,30) 98 | g8-d, LP PASS and the 7 CNFs repeated |
| (28,33) 108, (28,29) 98, (28,32) 105, (29,30) 103 | under way at g8-d |
| (25,34) 102, (26,36) 109 | g8-d and audit, proved |
| (27,35), (28,34), (27,36), (28,35) | outside review of `PROFILES.md` under way |
(26,29)@94: g8-b's assembly passed at 19:35 (coordinator); not pinned yet.

## The table of the afternoon, one line per refutation
Missing in g8-d's strict chain at 732d3fb: the eleven below. "(m,n)@e": no graph with sides m, n, girth >= 8 and e edges. "Implication": complete, given the listed bounds. "Open inputs": not proved in that chain. The first table is newer where they differ.

| refutation | implication? | where, commit | open inputs | checked by | second run of the SAT steps |
|---|---|---|---|---|---|
| (26,29)@94 | **no**, running | zar, g8-b, g8-c, g8-e | none | audit read the split (b79781d5) | in preparation |
| (26,30)@96 | yes | g8-e `lp_26_30/`, last pairs by `col4/` | (26,29)<=93 | g8-e's own referee (`col4/referee/REPORT_C.md`) | not found |
| (26,33)@103 | **no**: 3 pairs left. **Not needed**, see below | `strict/`, 8584410; g10-a works on it | none (strict inputs only) | nobody yet | no |
| (27,32)@103 | **no**: 5 pairs left. **Not needed**, see below | `strict/`, 8584410; g10-a next | none (strict inputs only) | nobody yet | no |
| (28,29)@99 | yes | g10-c `two_28_29/`, f0474b8d | (26,29)<=93 | audit: all 13552 pairs, replay pass (`lp-referee/MAXROOT.md`) | under way at audit |
| (28,30)@101 | yes | `../lp_28_30/`, bcbdb9e, with g8-c 43208db for the last pair | (26,29)<=93, (26,30)<=95, (28,29)<=98 | pair 5: audit, replay pass; pairs 0-4: audit script run here only | pairs 0-4: g10-d, 127 of 127, CNF and proof hashes equal (154cf24) |
| (29,29)@101 | **no**: 8 of 18225 pairs left | g10-c; since 18:54 g10-c and g10-a | (26,29)<=93, (28,29)<=98 | audit: the 18217 others | no SAT step yet |
| (29,31)@106 | yes, LP only | g10-c `minimal_29_31.csv`, pinned as implication by g8-d 732d3fb | (26,30)<=95, (28,30)<=100 | audit and g8-d, 49490 of 49490 | not needed, no SAT |
| (29,32)@108 | yes | zar `g8-hard/`, 9d4696dd | (26,29), (26,30), (28,29), (28,30), (28,32), (29,31) | g8-d (`REPORT_29_32.md`), audit: LP side; all 100 CNF hashes regenerate | g8-d asks for one |
| (30,30)@106 | yes, new | `lp3030/` | (26,29)<=93, (26,30)<=95, (28,29)<=98, (28,30)<=100, (29,29)<=100 | exact audit here; zar: same count and same last pair | no (8 short CNFs) |
| (31,31)@111 | yes | `../implications.jsonl` | as recorded (26,29), (26,30), (26,31), (27,29), (27,30), (28,29), (28,30), (29,29), (29,30), (29,31), (30,30), (30,31); not minimised | referee script here, clean | re-proved outside (coordinator, g8-d, audit: 280 of 280 proofs of `../`) |

(28,32)<=105 and the other cells marked "one line consequence" in that status file follow by deletion or from `minimal_28_32.csv` (g10-c, checked by g8-d) once these are there.

**(26,33) and (27,32) are not needed.** In the recorded inputs of (25,34), (26,36), (27,33), (27,35), (27,36), (28,32), (28,34), (28,35), (29,34), (31,31) these cells occur only with 103, which deletion gives, never with 102.
(30,33) and (31,32) run on `lp/inputs.csv`, which has neither.

**Needed and not refuted: (26,29)@94 (running, close to done) and (29,29)@101.** Whether it can be avoided (101 in place of 100) is being tested for (29,34) and (31,31).

**(27,33) <= 105** is read by (29,34) and (30,33). It needs no open cell: it follows by counting alone from strictly proved bounds, as do (26,31) <= 98 and (28,33) <= 108 (`../strict_counts/`; checked by this thread's scripts only).
**(29,29) <= 100 is not needed** by (29,34)@113 (exact audit passes with 101) nor, by LP count, by (31,31)@111 (`lp3131/`, audit still to run). (30,30)@106 needs it so far.

## Two versions of the theorem
**(a) Own proofs only.** E(63) = 112 and E(64) = 115 hold when every needed line above is closed without open inputs; the splits themselves are finished.

**(b) Accepting the published lists.** Many smaller cells are "read off list" in `status.csv`: their values are in the complete Afzaly-McKay lists. Whoever accepts the completeness of those lists as an upper bound
needs own proofs only for cells marked "new" there. Of the inputs used here, three new ones are not strictly proved: (26,29)<=93, (26,30)<=95, (29,32)<=107. So version (b) waits for
(26,29)@94 alone among computations ((26,30) and (29,32) are implications whose remaining inputs are then listed or follow), and for a second run of the SAT steps of (26,30) and (29,32).
This project does not count the lists as proof; (b) is a conditional statement and must be quoted with its condition.
