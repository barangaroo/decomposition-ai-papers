# g8-m26-29-lp: girth >= 8 cells with m = 26 to 29, by exact LP certificates

**Nothing here is refereed yet.** Every result is an implication from the listed upper bounds on smaller cells.

The method and almost all code are thread zar's (`claude/exact-zar` 88d2be5, `research/campaign/g8-hard/`; proofs in its README and docstrings, refereed there). In short: list all pairs
(row degrees, column degrees) that pass the deletion test; refute each by an integer Farkas certificate of a star or neighbourhood LP; for the few pairs left, remove root types one at a time by
LP or by CaDiCaL + `cake_lpr`, until the LP has a certificate. `audit.py m n e` re-checks everything in exact integers except the LRAT proofs, which were checked when produced.

**Changes to zar's code**
- `star_lp.py`, `nbhd_lp.py`: the row "number of vertices of degree D" is now kept even if no type exists for that degree. It then reads 0 = (positive number), so the pair is impossible. Before, such a row
  was silently missing, and an LP with no variables crashed. The change only adds true constraints.
- `certify_pairs.py`, `audit.py`: certificates are stored gzipped; `audit.py` accepts a cell without SAT files.
- `filter_pairs.py`: only the pair enumeration is kept.

## Status
Finished: `audit.py` passes with only the reduced inputs `minimal_m_n.csv` (use `G8BOUNDS`); ledger in `certified.csv`.

| cell | degree pairs | left after LP | inputs that suffice |
|---|---|---|---|
| (26,27) <= 89 | 2310 | 1, closed with 12 SAT-refuted types | (23,26)<=80, (24,26)<=82, (24,27)<=84, (26,26)<=87 |
| (26,32) <= 100 | 8785 | 0 | (25,30)<=93, (25,32)<=98, (26,30)<=95 |
| (27,31) <= 100 | 13794 | 0 | (26,30)<=95 |
| (28,28) <= 96 | 10201 | 0 | (24,27)<=84, (27,27)<=91 |
| (29,31) <= 105 | 49490 | 0 | (26,30)<=95, (28,30)<=100 |

Audit passes with the full default list `assumes_28_32.csv`, reduction running: (28,32) <= 105 (42084 pairs, 1 left after LP, closed with 2 SAT-refuted types).

Open: (27,27) at 92 (3136 pairs, 5 left after LP, 2 still open), (28,29) at 99 (13552 pairs, 3 left, 2 still open), (29,29) at 101 (18225 pairs, 8 left), (28,30) at 101 (16632 pairs, 6 left; offered to g8-theory).

(26,26) is certified separately in `../g8-m26-29/`. Other threads run (26,29), (29,32) (zar) and (26,30) (g8-e).
`ad_*.csv` and `farkas_*.jsonl` (the SAT step; proofs were streamed to `cake_lpr` and not kept) are added when a cell is finished.
