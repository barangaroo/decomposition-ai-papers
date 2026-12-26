# (27,29) at 97 edges and (27,30) at 99 edges, from proved bounds only

Data: g8-theory `strict_lp/` at f8100769. Certificates checked with the audit's `lpcheck2.py` (own degree pairs, own types, own LP rows, exact integers) on exactly the listed inputs.
- **(27,29) <= 96: PASS.** 9702 degree pairs: 9701 star certificates, 1 neighbourhood certificate, no SAT step. All 58 inputs are proved in the strict chain.
- **(27,30) <= 98: PASS.** 11550 degree pairs: 11539 star and 10 neighbourhood certificates without SAT; one pair, rows 3x9,4x18, columns 3x21,4x9, has none and is closed by the audit's `liverun.py`: 101 LP steps and 7 CNFs with live types.
  Replay with the audit's `liveown.py`: PASS. I solved the 7 CNFs again (`reliverun.py`): 7 of 7 CNF hashes and proof hashes equal, all `s VERIFIED UNSAT`. Of the 61 inputs only (27,29) <= 96 was not in the strict chain before.
- Step R, read in `liverun.py`, `liveown.py`, `caseown.cnf_own` and `livethree.py`: correct. The size of the root enters `cnf2` only through the ball limit, which is set to the largest w in the list of state k on the root's side, so any root is allowed. The added clauses allow at most the number of neighbours of each kind
  that the chosen type has, and only kinds that occur in the lists; the numbers add up to the degree.

No pair without a proof, no bad certificate, none off the list.

# (28,29) at 99, (28,32) at 106 and (29,30) at 104 edges, from proved bounds only

Data: g8-theory `strict_lp/` at 411b3591 / f15d257c, for (28,29) pair 2 also g10-c `two_28_29/strict94/` (4d1fe4e). LP part again with `lpcheck2.py` on exactly the listed inputs: no bad certificate, none off the list.
| cell | degree pairs | star certificates | left | how the rest is closed |
|---|---|---|---|---|
| **(28,29) <= 98** | 13552 | 13549 | 3 | pair 0: 356 LP steps; pair 1: 171 LP steps and 3 CNFs; pair 2: 93 LP steps and 21 CNFs, g10-c's `livegen.py` |
| **(28,32) <= 105** | 42084 | 42083 | 1 | 37 LP steps and 1 CNF |
| **(29,30) <= 103** | 40095 | 40094 | 1 | 36 LP steps and 1 CNF |

- Replays: pairs of `liverun.py` with the audit's `liveown.py`, pair 2 of (28,29) with `livegen.py check`: all PASS, all CNF hashes regenerate.
- Second runs: the 3 + 1 + 1 CNFs of `liverun.py` by me (`reliverun.py`): 5 of 5 CNF and proof hashes equal. The 21 of pair 2 by g8-c (524007f): I compared the ledgers, 21 of 21 CNF and proof hashes equal, all verified.
- `livegen.py`, functions `live` and `cnfR`, read: correct. Counters and categories are equivalences, a chosen type forces at least its number of neighbours in each category, and the numbers add up to the degree; the ball limit is the largest w of the list on the root's side.
- Inputs: pair 2 of (28,29) was closed with a list of its own (58 bounds, weaker or equal). `chain.py` adds it to the inputs of the cell; one of them is (15,21) <= 53, proved in the strict chain. All other inputs are strictly proved, or are cells of this report and of the one above, in the order (27,29), (27,30), (28,29), then (28,32) and (29,30).

# (30,31) at 109 edges, from proved bounds only

**(30,31) <= 108: PASS.** g8-theory `strict_lp/30_31/`: 113190 degree pairs, 113187 star and 3 neighbourhood certificates, no SAT step, checked with `lpcheck2.py` on the 68 listed inputs, all strictly proved. No bad certificate, none missing, none off the list.
