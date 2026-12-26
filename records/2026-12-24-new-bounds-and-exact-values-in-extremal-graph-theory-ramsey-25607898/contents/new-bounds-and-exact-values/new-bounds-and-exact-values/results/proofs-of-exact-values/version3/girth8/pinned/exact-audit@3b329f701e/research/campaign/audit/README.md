# Independent audit of the 41 exact values

**Verdict: no value is wrong. 41 of 41 are correct as far as this audit can tell; 1 of them is not new.**

- **R(C4,K_{1,102}) = 113: correct, NOT NEW.** The same value with the same construction is in the public repository `zach7036/ramsey-c4-stars-102-103` (8 August 2026), rebuilt and checked here (`prior_zach7036_check.py`). Lower-bound
  graph checked with own code, upper bound derived again.
- **13 girth-8 and 27 girth-10 cells: correct.** Every lower-bound graph passes an own checker. Every upper bound was proved again here from own bounds only; none is merely hash-checked. No earlier publication found.

| family | m | n | value | graph checked | upper bound re-proved by | second own encoding | verdict |
|---|---|---|---|---|---|---|---|
| girth 8 | 8 | 11 | 23 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 8 | 13 | 26 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 9 | 13 | 28 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 10 | 12 | 28 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 9 | 15 | 31 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 10 | 14 | 31 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 9 | 16 | 33 | yes | deletion from own bounds | yes | PASS |
| girth 8 | 10 | 15 | 33 | yes | deletion from own bounds | yes | PASS |
| girth 8 | 11 | 14 | 33 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 11 | 15 | 35 | yes | deletion from own bounds | yes | PASS |
| girth 8 | 12 | 15 | 37 | yes | own CNF, cake_lpr | yes | PASS |
| girth 8 | 12 | 16 | 39 | yes | deletion from own bounds | yes | PASS |
| girth 8 | 13 | 15 | 39 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 9 | 11 | 22 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 10 | 13 | 26 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 11 | 14 | 29 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 13 | 19 | 39 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 14 | 18 | 39 | yes | own CNF, cake_lpr | no | PASS |
| girth 10 | 14 | 19 | 41 | yes | deletion from own bounds | yes | PASS |
| girth 10 | 15 | 18 | 41 | yes | deletion from own bounds | yes | PASS |
| girth 10 | 14 | 20 | 42 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 15 | 19 | 42 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 15 | 21 | 45 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 16 | 21 | 47 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 17 | 20 | 47 | yes | own CNF, case split, cake_lpr | no | PASS |
| girth 10 | 15 | 23 | 48 | yes | own CNF, cake_lpr | yes | PASS |
| girth 10 | 16 | 22 | 48 | yes | own CNF, case split, cake_lpr | no | PASS |
| girth 10 | 16 | 23 | 50 | yes | deletion from own bounds | no | PASS |
| girth 10 | 17 | 22 | 50 | yes | own CNF, case split, cake_lpr | no | PASS |
| girth 10 | 18 | 21 | 50 | yes | own CNF, case split, cake_lpr | no | PASS |
| girth 10 | 16 | 24 | 51 | yes | own CNF, case split, cake_lpr | no | PASS |
| girth 10 | 17 | 24 | 53 | yes | own CNF, cake_lpr | no | PASS |
| girth 10 | 17 | 25 | 54 | yes | own CNF, case split, cake_lpr | no | PASS |
| girth 10 | 17 | 26 | 56 | yes | deletion from own bounds | no | PASS |
| girth 10 | 18 | 25 | 56 | yes | own exact LP certificate, no SAT | no | PASS |
| girth 10 | 18 | 26 | 58 | yes | own CNF, cake_lpr | no | PASS |
| girth 10 | 19 | 25 | 58 | yes | own exact LP certificate, no SAT | no | PASS |
| girth 10 | 18 | 27 | 59 | yes | own CNF, cake_lpr | no | PASS |
| girth 10 | 19 | 27 | 61 | yes | own exact LP certificate, no SAT | no | PASS |
| girth 10 | 20 | 29 | 66 | yes | deletion of a column from (20,28) <= 64, which has an own LP certificate | no | PASS |

(`verdict.py` makes this table from the ledgers.)

## How the upper bounds were proved again
- **Own CNF, cake_lpr** (28 cells, 6 of them with a complete case split): encoder `aenc.py`, written from the definition before the project's encoders were read: other cardinality encoding (totalizers cut to proved ranges), other cycle encoding,
  soundness in `SOUNDNESS.md`. Only `s VERIFIED UNSAT` counts. Bounds on smaller cells come from this folder's own ledgers, the star lemma and deletion (`bounds.py`); nothing external is read.
- **Deletion** (8 cells): one vertex of least degree removed, from own bounds.
- **Exact LP certificate, no SAT** (4 cells: (18,25), (19,25), (19,27), and (20,29) through (20,28)): `g10-referee/ownlp.py`, `run_ownlp.sh`, `ownlp_log.txt`. All possible local configurations are listed, and an integer certificate shows that no
  numbers of them fit; or none is left. These four rest on the correctness of a Python program, not on `cake_lpr`. Controls (`ownctl.py`, `ownctl_log.txt`): 32 known extremal graphs with their true number of edges, among them the 56-edge graph of (18,25), 0 configurations lost (a further control, the 64-edge graph of (20,28), could not be run: with these bounds a column of degree 0 is possible at 64 edges and `ownlp.py` stops because it lists no such columns; the proof itself is at 65 edges, where every degree is at least 1);
  for 31 of them the LP equations were also tested, 0 violated. Three small graphs did not finish within 60 s. The project's own `cake_lpr` proofs for these four cells are separate evidence; their CNF hashes regenerate.
- **Second own encoding** (paths counted instead of the row graph, sides exchanged): all 13 girth-8 cells and 11 of 27 girth-10 cells (`second_run.csv`). (14,18) had no answer within 60 s; the others were not run.

## Other checks
- **Hashes:** all CNFs of the project regenerate, 214 of 214 (girth 8) and 111 of 111 (girth 10) (`hash_check.txt`).
- **Deletion bounds:** 784 (girth 8, with C4) and 886 (girth 10) cited bounds, 0 errors; no chain uses Afzaly-McKay (`check_deps.py`, `deps_check.txt`).
- **Encoder tests:** brute force on small cells, known graphs inserted in the CNFs, case-split tests, counting tests: no failure (`brute_log.txt` and the scripts named in `SOUNDNESS.md`).
- **Elementary?** None of the 40: the best bound from the star lemma, deletion, a known value of ex(N) and Hoory's bound is exactly 1 above in every case (`elementary_out.txt`).
- **Prior art:** Zenodo (many queries, newest deposits included), GitHub, web: nothing for the 40 cells. Two things to say openly: a search cannot prove absence, and the values are implicit in the lists of Afzaly and McKay for
  anyone who accepts those lists as complete.

## Further work of this folder (asked for by the coordinator)
- `chain-referee/`: referee of g8-chain, attacks on it, inputs traced.
- `lp-referee/`: LP certificates, caps and coverage of other threads' girth-8 cells; `MAXROOT.md`: own second proofs of (24,26) = 82, (24,27) = 84, (26,26) = 87, (25,30) <= 93.
- `g10-referee/`: configuration-LP cells of girth 10. By `ownlp.py` also (19,28) <= 62, (20,28) <= 64, (20,30) <= 67.
- Extra girth-8 bounds with the own encoder: (13,17) <= 42, (14,16) <= 43, (14,17) <= 44, (14,18) <= 46, (14,19) <= 48, (15,18) <= 48, (15,21) <= 53, and by deletion (15,19), (15,20), (15,22) <= 55, (15,23) <= 57.
