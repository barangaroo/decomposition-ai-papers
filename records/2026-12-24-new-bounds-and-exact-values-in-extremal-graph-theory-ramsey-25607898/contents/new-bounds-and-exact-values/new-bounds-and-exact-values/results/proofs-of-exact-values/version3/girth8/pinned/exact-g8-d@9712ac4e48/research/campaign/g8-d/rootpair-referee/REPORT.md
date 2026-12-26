# Referee report: g10-c's `rootpair.py` (`g8-m26-29-lp/`, 47efe8c)

**Verdict: PASS for the method and the code. No error found.** The audit thread passed the tool too, independently. This says nothing about any particular cell.

What the tool claims: a degree pair (R, C) with least degree 3 on both sides is impossible if every case of a list is refuted by a CNF, where a case is the neighbourhood shape of a root column with the sizes of the other columns
(`g8-m26-29`, Lemmas 1 to 5, refereed there). It uses no bound of any other cell. A case that takes too long is split on the leaf rows of the first child column.

## Read by hand
1. **Lemmas 1 to 5 apply** with r2 = c2 = 0, because R and C have least degree 3 (asserted in `case_list`). No minimum degree has to come from smaller cells.
2. **Restriction of the case list.** Root, children and free columns are all n columns, so their sizes are C. The root rows are rows of the graph, so at most #{R >= t} of them have degree >= t; a root row's degree is its number of children plus one. Correct.
3. **Added clauses.** The counters are only forced upwards ("at least t ones" implies ge[t]), so true values satisfy them for a real graph. Rows outside the root: at most #{R >= t} minus the root rows of degree >= t, which are fixed by the case.
   For t = max R + 1 this forbids larger degrees. Correct. The restriction is the same for all labellings, so Lemma 5 (largest labelling) is not disturbed.
4. **Split.** The leaves y_1, y_2, ... of the first child column share that column, so no other column contains two of them. In a class of equal free columns the ones of y_1..y_(r-1) are in the first p columns; the other columns of the class are 0 in all
   rows above y_r, since root rows meet no free column. The columns are ordered, so the ones of y_r come first among them. y_r meets the child column and free columns only, so its number of ones there is its degree minus 1, between 2 and max R - 1. Correct.
5. **Coverage** (`leaves`): a node counts if it is verified, or if it has children and all are covered. A node with an empty list of children counts as open, which is stricter than necessary. Correct.
6. `audit` lists the cases and sub-cases again and compares the CNF hash of every node it uses.

## Tests (`ref_rootpair.py`)
Real girth-8 graphs with least degree 3, sampled and labelled by the code of the earlier referee of `g8-m26-29` (own root choice and own search for the largest labelling), not by g10-c's `validate_rootpair.py`.

| run | graphs | case lists compared | split levels followed | refused as they should be | failures |
|---|---|---|---|---|---|
| seed 11 | 40 | 35 | 94 | 60 wrong sub-cases, 27 wrong row sequences | 0 |
| seed 12 | 40 | 35 | 89 | 49 wrong sub-cases, 19 wrong row sequences, 1 excluded by the case list | 0 |

- Every graph's own case is in the list, its CNF accepts it, and so does the CNF of every sub-case on its path. `children()` equals my own enumeration at every level. 44 coverage tests with made-up sets of verified nodes: right every time.
- Nine broken versions of the tool (14 graphs each): all nine are noticed.
- In a first run one control of seed 12 was accepted. The fault was in my test: there the root rows alone exceeded the number of rows of large degree. The tool excludes that in the case list, not in the CNF. The test now asks the right part.
- A third run (seed 13, 40 graphs) had no failure either, with the first version of that control. The test was stopped there, when the audit's PASS came in.


## Remarks
- `audit` does not look at the proof hash: a row without one is accepted. Worth a check for 64 hexadecimal digits.
- Not covered: any ledger. None had been committed when this was written. A cell that uses the tool still needs its CNFs solved a second time.
- The solver, `cake_lpr` and python-sat's counters are the same as in the other parts of the campaign.
