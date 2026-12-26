# ex(23,25;{C4,C6}) <= 78 and ex(22,26;{C4,C6}) <= 78

An implication by thread zar's method (`../g8-hard/README.md` on claude/exact-zar; all code here is an unchanged copy of its 88d2be5). Run by g8-d.

- Claim: no 23 x 25 bipartite graph of girth >= 8 has 79 edges, **given** the 7 bounds in `minimal_23_25.csv`: (18,23)<=63, (20,23)<=68, (21,24)<=72, (22,22)<=70, (22,23)<=72, (22,24)<=74, (22,25)<=76
  (found by zar's `minimize.py` from the 42 of `assumes_23_25.csv`). All are proved in the strict chain of `../g8-chain/`, so the bound is unconditional once this ledger is refereed.
- 966 degree pairs. 962 are refuted by integer Farkas certificates alone (`pairfar_*`). The other 4 (`pairs_*`) need LP steps and 62 root types refuted by SAT (`ad_*`; 71 rows, 9 unused).
- `G8BOUNDS=$PWD/minimal_23_25.csv python3 audit.py 23 25 79`: AUDIT PASS (exact integers, every pair, every CNF hash of a used type).
- `python3 referee_check.py 23 25 79`: REFEREE PASS (standard library, written by zar's referee, no code shared with the thread).
- Not done: the LRAT proofs were checked by `cake_lpr` when produced and not kept; nobody has repeated them. No separate agent has refereed this cell.
- (23,25) is not a cell of `exact_table.csv`, so only the upper bound is claimed. Consequence: ex(24,25) <= 81 by deletion (82 edges leave >= 79 after deleting a row of degree <= 3), which is the table value.

## (22,26) <= 78: a second proof
The first proof is the pair ledger `../g8-chain/pairs/pairs_22_26_79.csv` (58 pairs, re-checked by the coordinator). This one uses the LP + SAT method and shares only the C4/C6 facts with it: 101 degree pairs,
100 refuted by certificates alone, one (rows 4x13,3x9; columns 4x1,3x25) with 5 SAT-refuted root types. It needs only four inputs, all proved in the strict chain (`minimal_22_26.csv`):
(18,23)<=63, (19,25)<=69, (21,26)<=76, (22,25)<=76. AUDIT PASS and REFEREE PASS with the same limits as above.
