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
| (28,32) <= 105 | 42084 | 1, closed with 2 SAT-refuted types | (26,29)<=93, (26,30)<=95, (27,31)<=100 |
| (29,31) <= 105 | 49490 | 0 | (26,30)<=95, (28,30)<=100 |

Closed later by other methods: (28,29) at 99, all 13552 pairs, see `two_28_29/` (`check.py` checks the whole cell); (27,27) at 92, its five leftover pairs closed by the audit thread (`claude/exact-audit` fa92c4a, MAXROOT.md).
Not pursued: (29,29) at 101 (18225 pairs, 8 left); no cell in use needs it. Shared with g8-c: the last pair of (28,30) at 101, see `two_28_30/`.
(28,30) at 101 (16632 pairs, 6 left) is being finished by g8-theory.

**`rootpair.py`** closes single stubborn pairs with the root-column split of `../g8-m26-29/` (Lemmas 1-5, refereed there), restricted to one degree pair. It uses no input bound. `audit.py` accepts such a pair only
after recomputing the case list and every CNF hash. The restriction and this tool are **not refereed yet**; `validate_rootpair.py` tests them on real graphs. In a square cell, `transpose.py` copies SAT refutations to the transposed pair.

(26,26) is certified separately in `../g8-m26-29/`. Other threads run (26,29), (29,32) (zar) and (26,30) (g8-e).
`ad_*.csv` and `farkas_*.jsonl` (the SAT step; proofs were streamed to `cake_lpr` and not kept) are added when a cell is finished.
