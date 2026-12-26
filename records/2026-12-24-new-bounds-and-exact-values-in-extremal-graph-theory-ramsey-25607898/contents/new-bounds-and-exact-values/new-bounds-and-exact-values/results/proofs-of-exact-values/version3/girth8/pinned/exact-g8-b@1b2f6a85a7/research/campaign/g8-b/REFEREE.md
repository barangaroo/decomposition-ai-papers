# Referee report, thread g8-b (row m = 15)

Adversarial check by a separate agent. No error affecting a claimed value was found.

| cell | claim | verdict |
|---|---|---|
| (15,16) | 46 | confirmed |
| (15,17) | 47 | confirmed (CNF route; the hand proof is also correct) |
| (15,18) | 48 | confirmed |
| (15,19) | 50 | confirmed (deletion from (15,18)) |
| (15,20) | 52 | confirmed (deletion from (15,19)) |
| (15,21) | 53 | confirmed |

## 1. Code reading
- C4, C6: exact. The C6 clause holds in every girth >= 8 graph, and with C4 it forbids every 6-cycle.
- Symmetry breaking: sound. The row-major lex-max matrix over row permutations and class-preserving column permutations satisfies
  both orderings at once. The lex clauses are satisfied by every ordered matrix.
- Cardinality is `CardEnc.equals`, exact. `rowmin` is 0 in all ledger runs (the CNF hashes match with rowmin 0).
- Types: `seqs` lists every non-increasing sequence. My enumerator gives the same sets: 174, 134, 101, 77.
- colmin = e - U(n-1) is valid after deleting edges down to exactly e.
- Verdict: a type is recorded as verified only if cadical returns 20, `cake_lpr` returns 0, its last line is exactly `s VERIFIED UNSAT`,
  and the pipe did not break. `cake_lpr` returns 0 even on a rejected proof (I tested a truncated one), so the string test is what
  matters, and it is there. I found no path by which a non-refutation is recorded as verified.
- Minor, no effect on the results: `run_types.py` exits 0 even when types fail; restart skips a type by name without comparing its CNF hash or
  rowmin (`audit.py` catches this); `__pycache__/` should not be committed.

## 2. Independent encoder (`referee_encode.py`)
Column-side C6, direct C4, own counter, own type enumeration, no pysat, no import of their code. These are bare CaDiCaL UNSAT answers, not checked proofs.

`rowcol` = rows lex sorted + equal-degree columns ordered by first row only (weaker than theirs):

| cell, e | types | re-refuted | unfinished |
|---|---|---|---|
| (15,16) 47 | 174 | 174 | 0 |
| (15,17) 48 | 134 | 134 | 0 |
| (15,18) 49 | 101 | 101 | 0 |
| (15,21) 54 | 77 | 77 | 0 |

`row` = rows sorted, no column symmetry breaking at all (partial; the unfinished types are timeouts, not SAT):

| cell, e | re-refuted | unfinished | limit per type |
|---|---|---|---|
| (15,16) 47 | 170/174 | 3x15,2x1; 4x1,3x13,2x2; 4x2,3x11,2x3; 5x1,3x12,2x3 | 25 s |
| (15,17) 48 | 130/134 | 3x14,2x3; 4x1,3x12,2x4; 4x2,3x10,2x5; 5x1,3x11,2x5 | 25 s |
| (15,18) 49 | 98/101 | 3x13,2x5; 4x1,3x11,2x6; 4x2,3x9,2x7 | 100 s for 3x13,2x5; 285 s for the other two |
| (15,21) 54 | 70/77 | 3x12,2x9; 4x1,3x10,2x10; 4x2,3x8,2x11; 4x3,3x6,2x12; 4x4,3x4,2x13; 5x1,3x9,2x11; 5x1,4x1,3x7,2x12 | 25 s |

- Self-contained ladder: from ex(15,1) = 15 alone, with `rowcol`, I recomputed ex(15,n) for every n = 2..21, using only my own previous
  step as the bound and finding a girth-checked SAT model below each refuted value (or using a pendant column). It ends
  ex(15,13..21) = 39, 42, 45, 46, 47, 48, 50, 52, 53. So the values do not depend on the (13,15) ledger row, except through bare solver UNSAT.
- SAT at the true value: 3x14,2x2 (n=16), 3x13,2x4 (17), 3x12,2x6 (18), 3x12,2x7 (19), 3x12,2x8 (20), 3x11,2x10 (21), models checked by BFS.
- Encoder validation: agrees with brute force on 8 small shapes (1048 CNFs, both modes); 53 certificate graphs are all SAT at their own
  type, models checked; the ladders for m = 7, 9, 10 (n <= 14) agree with every `exact_table.csv` value in that range.

## 3. Their CNFs, end to end
Regenerated, proof written to a file, checked by `cake_lpr`. CNF hash, proof hash and proof size all match, and all are `s VERIFIED UNSAT` (10 types):
(15,18) 3x13,2x5; 4x1,3x11,2x6; 5x1,3x10,2x7. (15,17) 3x14,2x3; 4x1,3x12,2x4. (15,16) 3x15,2x1; 4x1,3x13,2x2.
(15,21) 3x12,2x9; 4x1,3x10,2x10; 14x1,2x20. The other 476 LRAT proofs were not re-run. `audit.py` was re-run: all 486 CNF hashes regenerate, ALL OK.

## 4. Hand proof of ex(15,17) <= 47
Correct as written, given ex(15,16) <= 46 and ex(13,15) <= 39. Steps 1 and 2 were checked by hand.
Step 3 by computer: of the 41612 sequences t with sum 42, only 10 have 2T <= 252 (T = 120: 1, 122: 2, 124: 2, 126: 5). Over all choices of three distinct pairs
with P <= 252-2T, the only survivor is the triangle on the three t = 2 points at T = 120, a C6.

## 5. Dependencies and lower bounds
- Deletion arithmetic in `deps.csv`: all steps correct. The two steps offered to g8-c, (15,22) <= 55 and (15,23) <= 57, are also correct.
- (13,15) <= 39 is a real `cake_lpr` row, not an Afzaly-McKay value. It rests on (12,15) <= 37, which rests on (11,15) <= 35 (averaging from (11,14)) and
  (12,14) <= 36 (in `certified_upper_readoff.csv`); both rest on (11,14) <= 33, which rests on (10,14) <= 31 (plain SAT).
  I re-ran all five SAT rows, (10,14), (11,14), (12,14), (12,15), (13,15): CNF and proof hashes match, all `s VERIFIED UNSAT`.
  The ledger log says the (10,14) verdict was captured from an orphaned process; this re-run removes that doubt.
- Lower bounds: with my own graph6 decoder, bipartition search and BFS, the graphs for n = 15..20 have the stated edges, sides and girth >= 8.
  (15,20) plus a pendant column gives 53 edges for (15,21).

## What remains trusted
The CNF encoder and the type split are outside `cake_lpr`; they rest on the written proofs, this reading, and the agreement of two independent encoders.
Both encoders use the same reduction (delete to exactly e edges, split by column degrees) and the same solver.
