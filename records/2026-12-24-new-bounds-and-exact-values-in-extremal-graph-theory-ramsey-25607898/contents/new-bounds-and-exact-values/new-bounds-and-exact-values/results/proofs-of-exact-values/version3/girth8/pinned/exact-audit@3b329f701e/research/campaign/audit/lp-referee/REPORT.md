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

# (28,32) at 106 edges, g10-c 47efe8c, with `minimal_28_32.csv`: LP and coverage PASS, an implication

42084 degree pairs, 42083 star certificates valid, 1 pair with 1 LP step and 2 root types left to SAT, both in the ledger. Inputs: (26,29) <= 93, (26,30) <= 95, (27,31) <= 100; none of the three is in g8-chain at that value yet.

# `rootpair.py` of g10-c (47efe8c): method and code PASS, no gap found (read line by line)

- **Restriction to a pair:** all degrees are at least 3 (asserted), so the lemmas hold with r2 = c2 = 0. The columns of a case are all n columns, so their sizes must be C; the root rows are rows, so for each t at most #{R >= t} of them have
  degree >= t. Both are necessary, so the restricted list still contains the case of every graph with this pair. No bound on a smaller cell is read.
- **Row-degree clauses:** the counters are forced upwards only, and the limit for the non-root rows is #{R >= t} minus the root rows of degree >= t: true in every graph with this pair.
- **Splitting:** the leaf rows of the first child column share that column, so no free column contains two of them; a leaf row meets no other column of the ball (C4 or C6), so it has d - 1 ones among the free columns. In a class of equal
  free columns, those not yet used are equal in all rows before, so the lex order puts the ones of the next leaf row first among them. The count vectors listed are all of these. It holds in the labelling of Lemma 5, where all other orders hold too.
- **Coverage check:** a node counts only if verified or if all children are covered; without children it is uncovered; an empty case list is refused; hashes are rebuilt for exactly the nodes used.
- **Tests** (`rootpairtest.py`): 25 real graphs: case listed 25 of 25; 75 of 75 CNFs along their own split accept them; 10 of 10 controls with one row of high degree fewer allowed are rejected, 16 of 16 wrong sub-cases are rejected; at all 50 split
  levels the sub-cases equal an own brute-force list. As in the thread's own test, the labelling code (`validate.py`) is theirs.

# (27,31) at 101 edges, zar ebe8f6b, with the 58 bounds of `minimal_27_31.csv`: LP, coverage and caps PASS

- **Coverage** (`lpcheck2.py`, own lists; `lpcheck_27_31_101_zar_log.txt`): 111474 degree pairs, all with a certificate, none extra: 111426 star, 39 neighbourhood without SAT, 9 with SAT types. No LP steps. All valid.
- **SAT-refuted types** (`closure.py`, `closure_27_31_101_log.txt`): my LP check leaves 50 open; with the rows that their root caps lean on, 58 are needed, the thread's number. All have a verified ledger row, every cap uses earlier rows only, all 58 CNF
  hashes regenerate with the thread's encoder and the stored caps.
- **Caps** (`capcheck.py`, `capcheck_27_31_log.txt`): 60 root-cap records, all valid. No class caps.
- **Code:** encoder, caps and LP files are the same as at fc0a9ee, which passed for (26,34); `audit.py` changed only in reading a .gz file.
- **Inputs:** all 58 are pinned in g8-chain's strict derivation (`../chain-referee/inputs_check.py`). (26,29), (26,30) and (27,27) are not among them.
- **Lower bound:** the graph with 100 edges passes my checker. So ex(27,31) = 100 if the 58 refutations stand.
- **Not checked here:** the 58 refutations themselves. `used_27_31_101.json` now belongs to this proof; the older `lpcheck_27_31_101_log.txt` is about g10-c's proof.

# (29,32) at 108 edges, zar 2ea0166, with the 71 bounds of `minimal_29_32.csv`: LP, coverage and caps PASS

- **Coverage** (`lpcheck2.py`, `lpcheck_29_32_108_log.txt`): 60984 degree pairs, all with a certificate, none extra: 60979 star, 1 neighbourhood without SAT, 4 with SAT types. All valid.
- **SAT-refuted types** (`closure.py`, `closure_29_32_108_log.txt`): 74 left open by my LP check, 100 with those that root caps lean on, the thread's number. All have a verified row, order right, all 100 CNF hashes regenerate with the thread's encoder and caps.
- **Caps** (`capcheck.py`, `capcheck_29_32_log.txt`): 4 lists of class caps and 94 root-cap records, all valid. Programs of the thread unchanged since (27,31).
- **Inputs:** 65 of 71 are pinned in the strict chain. Open there: (26,29) <= 93 and (26,30) <= 95; and (28,29) <= 98, (28,30) <= 100, (28,32) <= 105, (29,31) <= 105, whose proofs wait for those two.
- **Lower bound:** the graph with 107 edges passes my checker. So ex(29,32) = 107 once (26,29) and (26,30) are proved and the refutations stand.
- **Not checked here:** the 100 refutations.

# (25,34) at 103 and (26,36) at 110 edges, g8-theory 2b63cb6 (`outer/`): LP PASS

- **(26,36):** 5482 degree pairs, all with a valid certificate (5480 star, 2 neighbourhood), none extra, no SAT. ex(26,36) <= 109 given 70 bounds, of which (26,29) <= 93 and (26,30) <= 95 are not in the strict chain yet; whether they are needed is not known, the list is not minimal.
- **(25,34):** 1520 pairs: 1518 star, 1 neighbourhood without SAT, 1 with one SAT type, row type 3:4.5 3:4.5 4:3.3.4. All 63 inputs are pinned. The type is refuted again with my own encoder (`refute_types.py`, `types_25_34_103.csv`): `s VERIFIED UNSAT`, 18 s. So **ex(25,34) = 102** rests on proved inputs and is fully re-checked here.
- **Lower bounds:** the graphs with 102 and 109 edges pass my checker.

# (26,29) at 94: Lemma D0 (g8-e `PROOF5.md`) and `fact2()` / "no2" in g8-b's `assemble.py` (26b9ecf): correct, by reading

- **D0.** If the size-2 column {u,v} has a row u of degree 3, deleting the column and u removes 2 + 3 - 1 = 4 edges and leaves 90 on 25 x 28, but ex(25,28) <= 89, which is pinned in the strict chain. So u and v have degree >= 4, and without the column every row has degree >= 3.
- **Use.** A case fixes the degrees of the four rows on the root column after that deletion (`c[2]`). By D0 none is 2, and the number of 2s does not change under the renamings that identify cases, so the cases without a 2 are enough. Counted here with `confU.cases(26, 8)`:
  21897 cases, 4941 without a 2. The CNFs are unchanged and do not use D0. It applies to all four pairs, since their row degrees are at least 3.
- **`fact2()`** proves the same fact by LP. Each step: integer y with y.A >= 0 on every live type and every slack, y.h < y.A_t, so type t cannot occur; dead types come from verified ledger rows, and those that are used, and all of the size-2 column, are re-checked with `verify_rows`;
  the pair number is compared with the degrees. At the end no type of the size-2 column with a degree-3 row may be left. Right. With D0 it is no longer needed.
- **"no2"** asks for every case without a 2: present, verdict verified, hash made again; an incomplete list fails. Right.
- **Not checked here:** the ledgers of the 4941 cases, the CNFs, and the proof of the case list (D1 to D5; `referee/REPORT_U.md` and `REFEREE_U.md` are by others).

# (26,29) at 94: the coarse split of g8-e with a size-2 column (`PROOF5.md` D1 to D5, `confU.py`, `encU.py`, `enc4.build` with `counts=False`): read line by line, no gap

- **D1, D2:** right. The cap for a root column with a point u of the size-2 column is one lower because v is not within distance 2 of it. The fan of every size-4 column is at most M-19, the limit used in `meets`.
- **D3, `confU`:** patterns grow by one member; every condition passes to sub-patterns, so nothing is lost; `canon` returns an image of the pattern itself, and the colouring uses only structure. `auts` gives renamings that fix the pattern; using fewer would only give more cases.
  The root is a line of largest fan; its four degrees run over 2..5, not below the number of size-4 lines on the point, up to those renamings.
- **D4, `encU.build`:** each clause holds in H. Checked one by one: number of joined points (2 deg + q, also for degree 2), meeting and non-meeting lines (two ball lines: fixed by the ball, since three lines meeting pairwise in different points are excluded), points on three lines,
  the marks, number of edges 92 = 94 - 2, at most top5 = 3 rows of degree 5 (H-degree 5, or marked with H-degree 4), which covers all four pairs.
- **D5:** the kept exchanges fix every root point on a further size-4 line and every size-4 ball line as a set, so all added statements stay true; twins and marks are named afterwards.
- **Run:** `runU.py` passes M, y, 92, 3, mark to the encoder; the verdict needs return code 20 and `s VERIFIED UNSAT`.
- **Own test** (`coarseplant.py`): real graphs with one size-2 column; pattern, root and degrees by own code, the renaming found by trying all. Seed 1, 12 graphs, 2 to 5 size-4 columns, 9 with a degree 2 in H: the case is in the list 12 of 12; its CNF satisfiable 12 of 12;
  the graph itself accepted (without symmetry clauses) 12 of 12; with one edge more rejected 12 of 12; top5 one too small rejected 1 of 1. A larger run is under way.
- **Not checked here yet:** the complete ledger with its hashes, and a second run of the cases.

# (26,36) at 110 edges again, g8-theory 3f69ed1 (`minimal_26_36.csv`, 69 inputs): PASS, and **ex(26,36) = 109 rests on proved inputs after one change**

- With the 69 bounds as given: PASS, 5482 of 5482 pairs. But one of them, **(26,31) <= 98, is not in the strict chain**: it follows by deletion only from the open (26,30) <= 95. The chain has (26,31) <= 99.
- With (26,31) <= 99 instead (`inputs69_26_36.csv`): the same 5482 degree pairs, every certificate valid, nothing missing. All 69 bounds are pinned. So neither (26,29), (26,30) nor (26,31) <= 98 is needed.
- No SAT step in this cell. The graph with 109 edges passes my checker.

# (29,34) at 113 edges, g8-theory 780dc8f (`order63/lp/`): LP PASS, an implication

79968 degree pairs on my list, all with a valid certificate (79965 star, 3 neighbourhood), none extra, no SAT (`lpcheck_29_34_113_log.txt`). So ex(29,34) <= 112 follows from the 79 bounds of `assumes_29_34.csv`. Nine of them are not in the strict chain:
(26,29) <= 93, (26,30) <= 95, (27,33) <= 105, (28,29) <= 98, (28,30) <= 100, (28,32) <= 105, (29,29) <= 100, (29,31) <= 105, (29,32) <= 107. (29,29) has no proof yet.

# Lemma D6 (g8-e dd42f6d, `runW.py`): correct

- **Count.** With t <= 3 rows of degree 5, G has 10 + t <= 13 rows of degree 3; u and v have degree >= 4 by D0 and may drop to 3 in H, so H has at most 15. By Lemma 2 the scores of the 8 size-4 lines add up to at least 2(32 - 15) = 34, so one is >= 5; the cap gives <= 6.
- **Cases.** `d6count.py`, all renamings of the 8 lines and all roots by brute force: 148 classes for the 11 patterns, the same as `runW.cases`.
- **Root not of largest fan.** `encU.build` and `place` never use that the root has the largest fan: the ball is built from the root's type, `NL` from its own fan, the outside lines and twins from the pattern, and the kept exchanges fix the size-4 ball lines of THIS root. The marks are named after
  the points are numbered. So D4 and D5 hold for any root. Test with real graphs (`coarseplant.py ... any`, only roots that are not of largest fan): running.
- **Update, g8-e 31170ba:** 14 patterns, `runW.py` unchanged: 195 cases, again the same classes by my own count.
- D6 needs D0, so a pattern may be closed by its D3 cases without a degree 2, or by its D6 cases; `complete()` counts a pattern only when all its cases are verified with equal hashes and the ledger has no SAT row.

# Lemma D7 (g8-e a1030bb: `PROOF5.md`, `encV.py`, `runV.py`, `check_nodeg2.py`): correct

- **Lemma.** With the root a size-4 line of largest score B, every size-4 line l has score(l) = fan(l) + 2*excess(l) <= B, so excess(l) <= floor((B - fan(l))/2); this is not only implied but equivalent. B is 5 or 6 by D6. The case list is that of D6: renaming the lines keeps the scores.
- **Clauses.** `ge[v,3]` off the root (D0; the root degrees are 3 to 5 by the list). Ball line: its three points off the root, with the known excess of its root point taken off; `ball` and `big` are in the same order as in `encU`. Outside line: it holds no root point, so its four points are all counted; a point of degree d gives d-3 true
  statements. A negative limit gives the empty clause. The names come from the same `place` call. The clauses speak of H and of named size-4 lines only; the kept exchanges fix the ball lines, and twins have equal fan and equal clauses, so D5 holds.
- **`encV.build`** replaces `enc4.build` during the call and restores it; the CNF of `encU` is otherwise unchanged.
- **Test with real graphs** (`coarseV.py`, `coarseV_log.txt`): 12 graphs with 3 to 18 size-4 columns. Root of largest score: 26 of 26 accepted, 4 of them with a point of the size-2 column on the root; one edge more: 26 of 26 rejected. Root not of largest score: 28 of 28 rejected by `encV` and accepted by `encU`. Seed 2, 40 more graphs with 2 to 18 size-4 columns: 107 of 107 accepted (13 with a point of the size-2 column), 107 of 107 rejected with one edge more, 90 of 90 not largest rejected by `encV` and accepted by `encU`. Seed 3, 15 graphs with at most 8 size-4 columns: 45 of 45, 45 of 45 and 16 of 16; and the full CNF with symmetry clauses satisfiable 15 of 15.
- **Labels.** `check_nodeg2.py` keeps the routes apart: a V (W) ledger is read only through `runV.complete` (`runW.complete`), which makes every CNF with its own encoder and closes a pattern only when all its cases are there; in a U ledger every hash is made with `encU`, so a V row there fails.

# Lemma D8 (g8-e 0724dfc, `runV.void`) and the new parts of `assemble.py` (g8-b a2496ad6): correct

- **D8.** H has 92 = 3*26 + 14 edges and all degrees are at least 3, so the excess over 3 adds up to 14. The root is a line of largest score B, one that meets another size-4 line if possible. If the root meets none, every line that meets another has score <= B-1, so its excess is at most floor((B-1-fan)/2); the others <= floor((B-fan)/2).
  Each point is on a size-4 line or free, and a free point has excess <= 2; points on several lines are counted more than once, which only helps. If the total room is below 14 the case cannot occur. The CNF of a case does not use the preference, so the remaining cases still cover every graph.
- **Count** (`d8count.py`, points of the lines built by own code): of the 195 cases 6 are void, two each for 3 patterns, room 12; the same as `runV.void`. (`PROOF5.md` names 2 of the 3 patterns.)
- **`assemble.py`:** `fact2()` is now Lemma D0 itself: it asks for one column of degree 2, all row degrees >= 3 and e - 4 > bound(m-1,n-1), here 90 > 89. "no2": a pattern is left out of the U list only if `runW.complete` or `runV.complete` closes it from ONE ledger, with that route's own encoder and hashes; every other case without a degree 2 needs a
  verified U row with the hash of `encU`. V rows have the cell name with ",V" or stand in files that are never read as U rows; if one got there, its hash would clash and the route would fail. `machines()` only counts. No gap.
- **Not done yet here:** running it on a fresh checkout.

# (29,34) at 113 with (29,29) <= 101: PASS

With (29,29) <= 101 in place of 100 the 79968 degree pairs and all certificates stay valid (`lpcheck_29_34_113_with101_log.txt`). So this cell does not need (29,29) at 101 edges, and 8 open bounds are left in its list.

# (30,30) at 106 edges, g8-theory ca3fce36 (`order63/lp3030`): PASS, an implication from 66 bounds

- **LP and coverage** (`lpcheck_30_30_106_log.txt`): 53361 degree pairs, 53360 star certificates, all valid; the last pair, 3x14,4x16 on both sides, leaves exactly the 8 types that the thread's ledger refutes. Its count is right: every row of degree 4 then has at least 3 neighbours of degree 3, 48 edges into 14*3 = 42 places.
- **The last pair again with my own encoding** (`liverun.py`, `live_30_30/`): closed in 24 steps, 8 CNFs with live types, all `s VERIFIED UNSAT`, the slowest 42 s; no type of degree 4 is left. So this pair has two proofs with different encoders. The plain CNFs of my older encoder (`refute_types.py`) gave no answer in 30 minutes for the first two of
  the 8 types and were stopped; that says nothing about them.
- **Inputs not in the strict chain:** (26,29) <= 93, (26,30) <= 95, (28,29) <= 98, (28,30) <= 100, (29,29) <= 100.

# Cells from strictly proved bounds only: (27,29), (27,30), (28,29), (28,32) (g8-theory 411b3591 `strict_lp/`, g10-c 4d1fe4e `strict94/`)

These versions do not use (26,29) <= 93 or (26,30) <= 95. Logs in `strict/`.

| cell | pairs on my list | LP certificates | gaps | how the gaps are closed | inputs |
|---|---|---|---|---|---|
| (27,29) at 97 | 9702 | 9702 valid | 0 | | 58, all in the strict chain (g8-d 63cdde1b) |
| (27,30) at 99 | 11550 | 11549 valid | 1 | pair 0: 101 LP steps, 7 CNFs | 61; besides the chain only (27,29) <= 96 |
| (28,29) at 99 | 13552 | 13549 valid | 3 | pair 0: 356 LP steps; pair 1: 171 and 3 CNFs; pair 2 (g10-c): 93 and 21 CNFs | 60, pair 2: 58; besides the chain only (27,29) <= 96 |
| (28,32) at 106 | 42084 | 42083 valid | 1 | pair 0: 37 LP steps, 1 CNF | 71; besides the chain only (27,29), (27,30), (28,29) above |

- The degree pairs without certificate are exactly those of the gaps files (`gapcheck.py`). All live-type proofs replay with `liveown.py`.
- **CNFs solved again here:** 7 of 7, 3 of 3 and 1 of 1, all `s VERIFIED UNSAT`. The 21 of pair 2 are g10-c's; the same steps were solved here with my own encoding, 21 of 21 `s VERIFIED UNSAT` (`sol_2829_2.txt`), so pair 2 has two encoders. The proofs of g8-theory were made with my `liverun.py`, so for them this is a second machine, not a second encoder.
- **Lower bounds:** the graphs with 96, 98, 98 and 105 edges pass my checker.
- So ex(27,29) = 96 and ex(27,30) = 98 are proved from proved bounds, and so are ex(28,29) = 98 and ex(28,32) = 105, as far as this audit can say. Second encoders are missing for the 7 + 3 + 1 CNFs made with `liverun.py`.

# (30,33) at 113 edges, g8-theory 6eeac38e (`order63/lp3033`): PASS, an implication

169425 degree pairs on my list, 169424 star certificates and one certificate that uses 2 SAT types, all valid (`lpcheck_30_33_113_log.txt`). These 2 types are also refuted here with live types and another encoder (`live_30_33/`). So ex(30,33) <= 112 follows from the 79 bounds of `assumes_30_33.csv`; at g8-d 63cdde1b nine are not in the strict chain:
(26,29) <= 93, (26,30) <= 95, (28,29) <= 98 and (28,32) <= 105 (both proved above), (28,30) <= 100, (29,29) <= 100, (29,31) <= 105, (29,32) <= 107, (30,30) <= 105.

# (26,29) at 94 and (26,30) at 96: the LP side of g8-b's assembly (aaae59e7), own check: PASS

| | (26,29) at 94 | (26,30) at 96 |
|---|---|---|
| degree pairs on my list | 8547 | 4235 |
| star / neighbourhood certificates without SAT | 8512 / 27, all valid | 4210 / 20, all valid |
| certificates with SAT root types | 3, valid; 11 types needed, hashes equal | 2, valid, 22 LP steps; 74 types needed, hashes equal |
| caps | 88 records, all valid | none |
| left for the case splits | 5: columns 2x1,3x20,4x8 with rows 5x3..., 5x2..., 5x1..., 4x16,3x10; and 4x16,3x10 with columns 3x22,4x7 | 3: columns 3x24,4x6 with rows 5x2,4x14,3x10; 5x1,4x16,3x9; 4x18,3x8 |
| inputs | 55, all in the strict chain (g8-d bf3d7995) | 58; besides the chain only (26,29) <= 93 |

So for (26,29) everything outside the 5 pairs rests on proved bounds. The five are for g8-e's splits: four by the coarse split (read above: D0 to D8), one by the split of `PROOF4.md` (read below).

# The split by the full arrangement of the size-4 columns (g8-e `PROOF4.md` C1 to C4, `conf6.py`, `encC.py`, `runC.py`): read line by line, no gap

It closes the pair 4x16,3x10 | 4x7,3x22 of (26,29) at 94 (2272 cases) and the three pairs of (26,30) at 96.
- **List (`conf6.configs`).** Meeting patterns: two members share at most one line, at most 4 on a line, three lines that meet pairwise go through one point; all pass to subsets, so growing by one member loses nothing. Then all degrees of the members (not below their number of lines), then all degrees of the other points of each line, under the cap
  score <= M-20 and the multiplicities of R, each point counted once. Of two lines whose exchange fixes the pattern with its degrees, the later has degrees not smaller; one per class under the renamings that fix the pattern. Right.
- **CNF (`encC.build`).** Number of points of degree >= k on each line; lines that meet in a point of the given degree, or not at all; points on three lines; for a line with score M-20 every other point is joined to one of its points. All true for any root line; two ball lines are fixed by the ball. The kept exchanges fix the ball lines as sets; twins have
  equal degrees and an exchange that fixes the pattern with degrees.
- **`runC.py --check`** lists the cases again, makes every CNF again and fails with a SAT row or a missing case.
- **Own test** (`coarseC.py`, `coarseC_log.txt`): 15 real graphs with 2 to 5 size-4 columns: arrangement in the list 15 of 15, CNF with symmetry clauses satisfiable 15 of 15, the graph itself accepted for every root line 57 of 57; a changed degree rejected 57 of 57, a meeting left out rejected 40 of 40. Only one of the graphs had a full line.
  Second round: 40 more graphs, 151 roots, everything right (151 changed degrees and 107 left-out meetings rejected), but no row of degree 5 in any of them, so nothing about the tables of (26,30) with 5x1 and 5x2.
  Third round (`NEED5=1`): 40 random girth-8 graphs made here by edge switching, 26 to 32 rows, each with a row of degree 5 on a size-4 column and 2 to 5 such columns: arrangement in the list 40 of 40, CNF satisfiable 40 of 40, the graph accepted for 154 of 154 root lines; 154 of 154 changed degrees and 102 of 102 left-out meetings rejected. A test, not a proof; a full line occurred only once.

# (31,32) at 113 edges, last pair (c4star fdf80a3): PASS

Replay with `liveown.py`: 59 LP steps and 37 steps R, no column type of degree 3 left. Second machine for the 37 CNFs, made again with g10-c's `livegen.py` (`livererun.py`, `livererun_31_32_113_log.txt`): 37 of 37 equal in CNF and proof hash, all `s VERIFIED UNSAT`. LP check of the whole cell with `lpcheck2.py` (own list of degree pairs, integers): 186219 pairs, 186205 star and 13 neighbourhood certificates valid, none off my list, exactly one pair without certificate: rows 3x11,4x20, columns 3x15,4x17, the pair above. So the cell is complete **as an implication** from its input bounds (`order63/lp3132/minimal_31_32.csv`), several of which wait for other cells: (26,29) <= 93, (26,30) <= 95, (29,29) <= 100, (30,30) <= 105, (31,31) <= 110 among them.

# (31,31) at 111 edges, LP route of g8-theory (df4d7ae0, `order63/lp3131`): PASS

Own list of 148225 degree pairs; a valid star certificate for every one, checked in integers with `lpcheck2.py`; no SAT step, no pair left. An implication from its input bounds, which include (26,29) <= 93, (26,30) <= 95, (29,30) <= 103 and (30,30) <= 105, but not (29,29) <= 100.

# (26,29) at 94 edges, final assembly on this machine: ASSEMBLY PASS

`assembly_26_29/ASSEMBLY_26_29_audit.txt` (commits of all parts in its head; g8-b's `assemble.py` at 8ef4da39; the published values of `exact_table.csv` were all replaced by 99999, so no bound can come from there).
- 8547 degree pairs: 8539 LP certificates, 3 with SAT root types, 5 by case splits, 0 open, 0 bad certificates, 55 input bounds. This run regenerated and compared 4818 CNF hashes of label U, 2272 of label C, 61 + 13 of W and 174 + 189 of V.
- 21897 coarse cases, 4941 needed after Lemma D0, 14 patterns closed by D6/D7, 4818 needed, 4818 verified.
- **Two machines** (`two_machines.py`, own count): no hash conflict. 4896 of the 4941 cases have two machines by label U; the other 45 lie in 13 patterns, each closed completely by label V on two machines. The 14th V pattern was run by V on one machine only, but its U cases are all verified twice. So nothing rests on one machine.
- Not covered by this command: the proof files are not checked again (the verdicts are those recorded in the ledgers), and the proofs of the 55 inputs are elsewhere (checked in the section on the LP side above).

# (26,30) at 96 edges, final assembly on this machine: ASSEMBLY PASS

`assembly_26_30/ASSEMBLY_26_30_audit.txt`, same checkout as (26,29), `exact_table.csv` blanked. 4235 degree pairs: 4230 LP certificates, 2 with SAT root types, 3 by case splits (label C: 5335 + 1242 + 172 arrangements, every CNF hash regenerated), 0 open, 0 bad certificates, 58 input bounds; label U is not needed.
- Two machines: all 6749 arrangements have at least two with equal CNF hash. The 74 SAT root types used by pairs 0 and 1 (own list, `used_all_26_30_96.json`) are exactly the 74 that g8-d repeated (31e58baf): CNF hash, proof hash and size equal, all verified.
- Inputs: 57 of the 58 are proved in the chain (`chain-referee/inputs_check.py` on g8-d's branch); the last is (26,29) <= 93, the assembly above.
- The proof files are not checked again by this command.
