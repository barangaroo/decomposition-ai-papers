# Second review of the LP models behind thread zar's g8-hard certificates (claude/exact-zar, 88d2be5)

**Verdict: PASS for `star_lp.py` and `nbhd_lp.py`, and the implication "five bounds => ex(23,32) <= 93" is re-proved completely with own code.**
(23,26) was checked afterwards, see the last section. The unfinished cells were not checked.

The implication: ex(6,11) <= 20, ex(19,25) <= 69, ex(21,26) <= 76, ex(23,28) <= 84, ex(23,31) <= 92 (`minimal_23_32.csv`) => ex(23,32) <= 93. The five bounds are assumptions, not checked here.

## What was done
| step | own code | result |
|---|---|---|
| degree pairs of (23,32) with 94 edges | `lpcheck.py` | 866, the same set as the certificates cover |
| 860 star certificates | own inequalities, own list of ALL star types, integers | 860 valid |
| 6 neighbourhood certificates | same | 6 valid, leaving 24 types to refute |
| those 24 types | `refute_types.py`, audit encoder, `cake_lpr` | 24 of 24 `s VERIFIED UNSAT` (`types_23_32_94.csv`) |

The 24 types are exactly the 24 verified rows of `ad_23_32_94.csv`.

## The inequalities, derived here
- **Edge labels:** each edge is counted once from its row and once from its column. An equality, so its multiplier may have either sign.
- **Pairs (`two`):** two vertices of one side have at most one common neighbour (no C4), so pairs with a common neighbour are at most all pairs.
- **Distance 3 (`three`):** let w have degree k. Its k neighbours i, and all vertices at distance 3 from w, are distinct and lie on one side of size M. Vertex i leads to S(i)-(k-1) of the latter, where
  S(i) is the sum of (degree - 1) over all neighbours of i. So sum S(i) <= M + k(k-2). Summed over the n_k vertices w of degree k this is the row in `star_lp.py`.
- **Neighbourhood LP, `three`:** a row and a column are adjacent or joined by at most one 3-path, not both. Each 3-path has one middle row, so it is counted once. (Read only: no (23,32) certificate uses it.)
- **Farkas:** y.A >= 0 on every possible type, y >= 0 on inequalities and y.h < 0 contradict x >= 0. My check is sound for any y, whatever the search did.

## Independence, and what I changed after comparing
`lpcheck.py` was written from README and docstrings. Three things were corrected while it still disagreed: the side convention of `three` and `two` (the docstring does not say which side the index names), the side
size in my own `three` bound, and the side in my own `two` bound. After reading `rooted.types` I added one exclusion rule I had missed (a neighbour with its cheapest vertices, without the centre).
Before that my list had 98 open types, a superset of the 24.

## Tests
- Known graphs, their own roots planted: 22 of 24 CNFs satisfiable on (23,32), (12,15) and (15,17); 2 timed out at 80 s; none refuted.
- Negative control: 150 certificates tried on another random pair, 6 fitted; 150 with one multiplier deleted, 31 still valid. Both are possible for a correct check, since a multiplier can be redundant.

## Remark
The docstring of `star_lp.py` should say that the side index in `two` and `three` is the side of the counting vertex. In `nbhd_lp.py` the same index in `two` means the side of the pair.


# (23,26) <= 80 (93011dd0b5f0..., e70088d1c204..., 39c01fa93593... = farkas, pairfar, ad at 88d2be5)

**Verdict: PASS, up to the SAT steps.** Implication: ex(18,23)<=63, ex(19,25)<=69, ex(21,26)<=76, ex(22,23)<=72, ex(22,24)<=74, ex(22,25)<=76 => ex(23,26)<=80. The six inputs are assumptions here.

`lpcheck2.py` adds the full neighbourhood LP (`two`, `three`, LP steps). Log: `lpcheck_23_26_81_log.txt`.
| step | result |
|---|---|
| degree pairs, own list | 2305, the same set as the certificates cover |
| star certificates | 2263 of 2263 valid |
| neighbourhood certificates | 42 of 42 valid, with all 1251 LP steps |
| types left to SAT, own full type lists | **439, all with a `s VERIFIED UNSAT` row in the ledger** |
| ten of the 439, drawn at random, own encoder | 9 of 10 refuted, `cake_lpr` verified (`types_23_26_81.csv`); the tenth was still running when this was written |

The ledger has 614 verified rows. 175 of them are not needed. 439 is also the number the thread's `audit.py` reports. **The other 429 SAT steps were not repeated here.**

**LP step:** if type t occurs, x = e_t + x' with x' >= 0 and A x' = h - A_t (<= on inequalities). Then y.(h - A_t) < 0 with y.A >= 0 on all live types and y >= 0 on inequalities is a contradiction, so t does not occur. Correct.

**Independence.** The star part was written before I saw their code. When I wrote the neighbourhood rows `two` and `three` I had already read `nbhd_lp.model`. I derived them from the definition and
tested them directly (`rowtest.py`): 27 real girth-8 graphs, among them the (23,26) and (23,32) witnesses, violate no row and have only types on my lists. 60 of the inequalities are met with equality.
Control: with the sign of the largest multiplier changed, 14 of 14 certificates were rejected.

**Test of the SAT encoding on these sizes** (`plantfix.py`): the known graph relabelled by hand into the layout, all entries fixed, must satisfy the CNF. 6 random roots each on (15,17), (20,24), (23,26) with 80 edges and
(23,32) with 93 edges: 24 of 24 satisfiable. So the fast refutations above do not come from an over-constrained encoding. (Letting the solver find the (23,26) graph itself timed out at 40 s in 8 of 8 tries, which shows nothing.)


# (23,25) <= 78 and (22,26) <= 78 (g8-d, `g8-d-hard/` at c7837de)

**Verdict on the LP side: PASS for both.** Same checker; the inputs in `minimal_23_25.csv` (42 bounds) and `minimal_22_26.csv` (4 bounds) are assumptions here.
| | (23,25) @79 | (22,26) @79 |
|---|---|---|
| degree pairs, own list, same as covered | 966 | 101 |
| star certificates valid | 954 of 954 | 98 of 98 |
| neighbourhood certificates that need no SAT step: valid, no type left | 8 of 8 | 2 of 2 |
| neighbourhood certificates with SAT steps valid | 4 of 4, 137 LP steps | 1 of 1 |
| types left to SAT, all with a verified row in the ledger | **62** (ledger 71) | **5** (ledger 6) |
| SAT steps repeated here | none (the coordinator did all 71) | 4 of 5 refuted with own encoder and verified; the fifth ran out of time at 85 s, a longer run is under way |

sha256 (first 12 digits: inputs, pairfar, farkas, ad): (23,25) e941cc60f745 6bdcedbfc146 45a03e8b35ab d0d1b609a761; (22,26) fa2716919c65 7ce3be3c7197 4a524c55c38d 72a90810d02e.

**Lower bound of (23,25) = 78:** `graph_23_25_78.txt`, the 80-edge (23,26) witness without a column of degree 2. Sides 23 and 25, 78 edges, girth 8, own check.
**Lower bound of (22,26) = 78:** `graph_22_26_78.txt`, the 81-edge (22,27) witness without a column of degree 3. Own check.
Whether (23,25) = 78 is already known was not searched here.

# (25,25) <= 83 and (25,29) <= 91 (g8-b, `g8-b/lp/` at e980543)

**Verdict on the LP side: PASS for both.** Inputs, assumed here: (25,25) needs ex(22,23)<=72, ex(22,24)<=74, ex(23,25)<=78; (25,29) needs ex(23,28)<=84, ex(24,27)<=84, ex(24,29)<=89, ex(25,28)<=89.
| | (25,25) @84 | (25,29) @92 |
|---|---|---|
| degree pairs, own list, same as covered | 900 | 2079 |
| star certificates valid | 895 of 895 | 2078 of 2078 |
| neighbourhood certificates that need no SAT step: valid, no type left | 4 of 4 | 1 of 1 |
| neighbourhood certificates with SAT steps valid | 1 of 1, 2 LP steps | none |
| types left to SAT, all with a verified row in the ledger | **7** (ledger 7) | **0** |
| SAT steps repeated here | 1 of 7 refuted with own encoder and verified when this was written; longer runs under way | - |

(25,29) <= 91 is therefore fully re-checked here as an implication. Lower bounds: the repo graphs for (25,25)=83 and (25,29)=91 pass my checker.
sha256 (first 12 digits: inputs, pairfar, farkas, ad): (25,25) 70685d3f94df 2c736fe725f9 b838ea532b1f 9ef07bb1ef65; (25,29) d88ce0696506 181e696bf53f (farkas empty) be03ee93e6ff.

**(23,25) with fewer inputs (89ccd67).** `minimal_23_25.csv` now has 7 bounds instead of 42: (18,23)<=63, (20,23)<=68, (21,24)<=72, (22,22)<=70, (22,23)<=72, (22,24)<=74, (22,25)<=76. The certificate files are unchanged. Same result
with only these 7: all certificates valid, the same count of 62 types left, all in the ledger (`lpcheck_23_25_79_7inputs_log.txt`).

**Own SAT samples of (22,26) and (25,25):** stopped at 4 of 5 and 1 of 7, because the coordinator re-proves these types. The missing ones failed only on time; none came out satisfiable.

# The m = 24 row (g10-c, `g8-row24/` at f7012a5)

**Verdict: PASS for all eight implications, complete (no SAT step anywhere).** Inputs exactly as in `minimal_24_n.csv`; they are assumptions here.
| cell | refuted | inputs | degree pairs, own list | star certificates valid |
|---|---|---|---|---|
| (24,28) <= 87 | 88 | (24,27)<=84 | 0 | - |
| (24,29) <= 89 | 90 | (23,28)<=84 | 1155 | 1155 |
| (24,30) <= 91 | 92 | (21,26)<=76, (23,28)<=84, (24,29)<=89 | 2838 | 2838 |
| (24,31) <= 94 | 95 | (24,30)<=91, (8,9)<=20 | 0 | - |
| (24,32) <= 96 | 97 | (23,28)<=84, (23,32)<=93, (24,30)<=91 | 1 | 1 |
| (24,33) <= 98 | 99 | (23,32)<=93, (24,32)<=96 | 3 | 3 |
| (24,34) <= 100 | 101 | (24,33)<=98, (6,11)<=20 | 0 | - |
| (24,36) <= 104 | 105 | (24,33)<=98, (6,11)<=20 | 0 | - |

**The four cells with 0 pairs need no enumeration.** Deleting a column of least degree is enough: 88-3 > 84; 95-3 > 91; 101-2 > 98; and for (24,36), 103-2 > 100 gives (24,35) <= 102, then 105-2 > 102. So (8,9)<=20 and (6,11)<=20
are not needed for them.

**g10-c's changes against zar's 88d2be5, read line by line: sound.** `star_lp.py` and `nbhd_lp.py` keep the class-size row when a degree class has no possible type. It then says 0 = (number of such vertices) > 0, a true contradiction, and
before the change the row was silently missing, which could only lose refutations. `audit.py` reads gzip and accepts missing `ad_` and `farkas_` files: without `ad_` no type counts as refuted, and without `farkas_` the pairs are reported
missing, so both can only make it stricter. `bounds.py` now insists on the header. `rooted.py` and `run_rooted.py` are unchanged. My checker shares none of this code.

**Controls:** (24,33) with (24,32) weakened to 97 leaves 10,968 pairs uncovered; (24,29) with one certificate removed leaves 1. **Lower bounds:** the repo graphs for all eight cells pass my checker with exactly these edge numbers.

# (24,26) at 83 edges (g8-theory, `lp_24_26/` at 5d863f7): PARTIAL, not a proof of ex(24,26) <= 82

As the thread says itself. My own list has 3080 degree pairs; 3063 star and 5 neighbourhood certificates are valid; **12 pairs have no certificate, exactly the 12 in their `gaps_24_26_83.txt`**. With the inputs
ex(22,23)<=72, ex(22,24)<=74, ex(23,25)<=78, ex(23,26)<=80, a graph with 83 edges must have one of these 12 pairs. I found no file on any campaign branch that refutes them.

# Four cells with m = 26 to 29 (g10-c, `g8-m26-29-lp/` at f7012a5)

**PASS as implications, complete (no SAT), from the full input lists `assumes_m_n.csv`** (54 to 66 bounds each, assumed, not checked here):
| cell | refuted | degree pairs, own list | star certificates valid |
|---|---|---|---|
| (28,28) <= 96 | 97 | 10201 | 10201 |
| (26,32) <= 100 | 101 | 8785 | 8785 |
| (27,31) <= 100 | 101 | 13794 | 13794 |
| (29,31) <= 105 | 106 | 49490 | 49490 |

The other cells of that folder are unfinished by its own README and were not checked.

**Unfinished cells of the same folder: partial check, none of them is proved by these files.** All stored certificates are valid; the pairs without one agree in number with the thread's README.
| cell, edges refuted | degree pairs, own list | valid certificates | open pairs |
|---|---|---|---|
| (26,26) at 88 | 1764 | 1761 | 3 (this cell is claimed separately in `g8-m26-29/`, by another method) |
| (26,27) at 90 | 2310 | 2309 | 1 |
| (27,27) at 92 | 3136 | 3131 | 5 |
| (28,29) at 99 | 13552 | 13549 | 3 |
| (28,30) at 101 | 16632 | 16626 | 6 |
| (29,29) at 101 | 18225 | 18217 | 8 |
| (28,32) at 106 | 42084 | 42083 | 1: rows 3x6,4x22, columns 3x22,4x10 (5 own root types at a degree-4 column) |

# g8-e's last root type of (23,28) (`g8-e/r23_28/` at b7a786f): encoding PASS

Statement: no girth-8 graph with row degrees 4x16,3x7 and column degrees 4x1,3x27 has all four rows of the degree-4 column of degree 3. This is one step, **not** the cell (23,28).
- **Read line by line, no gap:** the ball (4 + 16 points, 3 left over); P implies exactly one T outside the degree-4 column; T implies one line; points of degree d are joined to exactly 2d others, because all their lines
  have size 3; pairs of one group on different lines are not joined; the lex clauses, with the rule that a position whose mirror image came earlier may be skipped (at the earlier one the two entries were compared already).
- **Nine placements:** counted another way, by the numbers of chosen points per line and group: 9, and the thread has exactly one representative of each.
- **Clauses against real systems** (`r2328.py`): 40 random girth-8 systems with the ball for each of the 9 placements, brought by own code into a numbering that no allowed involution improves: 0 of 360 rejected. The
  exact-degree clauses were left out here, since random systems do not have those degrees; they were checked by reading only.
- **Control:** with one literal of one clause negated at random, the same test noticed 10 of 12.
- **Not done:** no own refutation of the nine cases, and no rerun of `cake_lpr`. The coordinator reports reproducing the 9 proofs and is re-solving the type with an own model.

# zar's class caps and root caps (`g8-hard` at 91ef6e2): method PASS, one hole in `audit.py`

- **(a) Lemma.** With N the type counts: mu*|class| <= y.A.N = y.h < mu(M+1). For a root cap a vertex of type r exists, so N - e_r is nonnegative and solves the system with h - A_r; this bounds the class among
  the other vertices, and the root is added again if it belongs to the class. Correct in `compute_rooted` and `check`.
- **(b) Order.** A row at position i may use only rows before `upto` <= i. Take a graph with this degree pair, and among the types it contains that are in the ledger the one with the smallest position. Its CNF assumed
  only that earlier types are absent, which is true in this graph, so the graph satisfies that CNF: contradiction. So nothing is circular. With several processes, `upto` is the number of rows seen before the run and the row is
  appended afterwards, so `upto` <= position always; the two present root-cap rows (positions 51, 52, both `upto` 51) are such a parallel pair.
- **(c) Symmetry.** A cap is a statement about the isomorphism class of the graph with its root type, so it holds in every labelling, the maximal one included.
- **(d) Orientation.** `oriented` exchanges the sides for a column root; right. Leaving the exchange out is noticed.
- **Certificates** (`capcheck.py`, own types and rows): all 20 stored lists of class caps and both lists of root caps are valid (`capcheck_log.txt`). Neither root-cap list leans on an earlier row.
- **Real graphs** (`captest.py`): 60 random girth-8 graphs, a random row root and a random column root each, a random set of absent types declared dead: 6644 caps, 0 violated, 5797 attained. All 120 package CNFs with caps and `blk`
  accept the graph. Lowering an attained cap by one: 89 of 115 rejected (inner rows are not counted, so not all can be). Sides not exchanged for a column root: 55 of 56 rejected or crashed.
- **HOLE in `audit.py`** (`auditgap.py`): it regenerates and checks only ledger rows whose type the final certificate uses. Rows that only a root cap leans on are never looked at. A made-up row (hash 000...) on which a root cap
  depends gives `ok`. The audit should follow these rows recursively. No present result is affected.

# (23,27)@83, (23,28)@85, (24,27)@85 of g8-b (f97d52f): LP and coverage PASS

`lpcheck2.py` and `coverage_check.py`, own lists. Each degree pair of the first two cells is in the coverage table exactly once.
| cell | pairs | star | nbhd | adaptive | root types left to SAT | pairs left to SAT |
|---|---|---|---|---|---|---|
| (23,27) at 83 | 622 | 615 | 2 | 1 | 3 | 4 |
| (23,28) at 85 | 528 | 518 | 3 | 2 (60 LP steps) | 19, one of them g8-e's `r23_28` | 5 |
| (24,27) at 85 (LP part only, provisional) | 505 | 501 | 0 | 3 (44 LP steps) | 28 | 1 |

An own proof of the SAT parts by another case split is described in `MAXROOT.md`; results are in `maxsat_*.csv`.

# Second look at the caps code (`g8-hard` at 00fa98f): PASS, the hole is closed

- `rooted.py` and `nbhd_lp.py` are unchanged since 91ef6e2, and the arithmetic of `caps.py` is too; the results above stand. `check` now returns the dead types whose columns violate an inequality. That is exactly the set a
  certificate needs, and it cannot be too small.
- `verify_rows`: positions strictly decrease along needed rows, so it ends and nothing is circular; every row reached gets the hash, certificate and order checks.
- `capcheck.py`, own lists: all root-cap records valid, 125 for (26,34), 51 for (26,29), 1 for (29,32). Where a record has a `needs` field it equals my list.
- `auditattack.py` (`auditattack_log.txt`), on a copy. Chains of needs reach depth 9 in the real data. Refused: a forged row two levels down that the first row does not need directly; that row moved behind the row that needs it; an
  emptied `needs`; a cap lowered by one; an extra cap without certificate. A record without `needs` is judged by its certificate and passes when honest, which is right.
- `merge.py`: an honest split of the ledger merges and passes. With a forged needed row the merge accepts it and the audit then refuses it; with all `needs` emptied and rows reversed likewise. So the audit catches these.
- **Limits.** (1) `merge.py` stops with a KeyError on records without `needs`; 122 of the 125 stored records are of that kind. It may already have appended earlier rows then. (2) If one type gets two root-cap records, the audit takes
  the last one and may refuse an honest ledger: a false alarm, never a false pass. (3) No audit of this kind can notice a row with the *right* CNF hash and a verdict that was never obtained: the refutation itself has to be re-run. This
  matters for rows merged from another thread.

# (26,34) at 105 edges, zar fc0a9ee, with the 63 bounds of `inputs63_26_34.csv`: LP, coverage and caps PASS

- **Coverage** (`lpcheck2.py`, own lists): 43099 degree pairs, all with a certificate, none extra: 43034 star, 40 neighbourhood without SAT, 25 with LP steps or SAT types (41 LP steps). All valid.
- **SAT-refuted types** (`closure.py`): my LP check leaves 142 open; with the rows that their root caps lean on, by my own lists, 185 are needed, the thread's number. All have a verified ledger row; every cap uses earlier rows only; all
  185 CNF hashes regenerate with the thread's encoder and the stored caps.
- **Caps** (`capcheck.py`, own types and LP rows, with the 63 bounds): 8 lists of class caps and 207 root-cap records, all valid.
- **Inputs:** traced through g8-chain at a527fab, 54 of the 63 are there at the needed value. The other 9 were not pinned there yet: (24,26), (24,27), (26,26) are proved in `MAXROOT.md`; (25,28), (25,29), (25,30), (25,32), (25,33) pass below;
  (26,27) <= 89 passed on the LP side only, with 12 SAT types not re-proved here.
- **Lower bound:** the graph with 104 edges passes my checker.
- **Not checked here:** the 185 refutations themselves.

# (25,28)@90, (25,29)@92, (25,30)@94, (25,32)@99, (25,33)@101 of g8-theory (4dbf45d): LP PASS

Own lists, minimal inputs: 1936, 2079, 2450, 2526, 2276 degree pairs, all with valid certificates. Only (25,30) needs SAT: 2 root types in one pair, rows 4x19,3x6, columns 4x4,3x26 (122 LP steps). The graphs with 89, 91, 93, 98, 100 edges pass.

# (26,32) at 101 edges, zar 3a7d1d8, with the 61 bounds of `minimal_26_32.csv`: PASS, the whole argument except the inputs

- 22590 degree pairs on my list, each with a valid certificate, none extra: 22589 star, 1 neighbourhood that leaves no type open. No SAT step.
- **When a star is dropped** (`star_lp.stars`, read line by line): the vertices at distance 2 are distinct, so (sum of leaf degrees - number of leaves) is at most the side minus 1; a leaf degree is not used more often than it occurs; the
  centre with its s cheapest leaves (they are added in ascending order) must meet req(1,s) or req(s,1) edges. All three are necessary conditions, and the early stop is right because later leaves are not smaller.
- The certificates were checked against my own star lists, which use only these three facts, and my own enumeration of the degree pairs gives the same number.
- **Real graphs** (`stargraphs.py`): extremal graphs of (26,32), (25,31), (24,32), also with 1 to 4 (1 to 2) random edges removed: 11 graphs, no star lost, degree pair always allowed.
- **Inputs:** all 61 are in g8-chain's strict derivation (3fa49b4) at the needed value; nothing circular. The graph with 100 edges passes my checker, so ex(26,32) = 100 from my side.
