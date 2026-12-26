# Referee report: PROOF5.md, confU.py, encU.py, runU.py (g8-e/col4)

**Verdict on the method: sound for mark = 1 (CELL 26,8,92,3,1) and for mark = 0 with smin (CELL 26,6,96,2,0,5).** No lost case, no false clause and no false refutation was found.
**The claims themselves are not yet proved by what I saw**: `run_U_26_29_b.csv` had 2142 of 21897 rows (all `s VERIFIED UNSAT`) when I read it, and I saw no CSV for the 965 cases.
Each claim holds once `runU.py OUT.csv --check CELL` says ALL OK. Code: `refereeU_check.py` (docstring lists the subcommands).

## By hand
- **D1** correct. u, v joined in H gives a C4 in G, a point joined to both a C6. H-degree <= 4 for u, v since G-degree <= 5; H-degree 2 only for u, v since G-degree >= 3.
- **D2** correct. If u is on c, v is off c, off the lines through u, and off lines through another point w of c (w would be joined to both). Fan <= score + 2 <= M-19 with a point of H-degree 2, else <= M-20; `meets` gets cap or cap-1 accordingly.
- **D3** correct. All conditions pass to subsets, so growth by one member reaches everything. A new member s closes a triangle exactly when two of its lines have a common neighbour off s, as tested. Two points cannot have the same member set.
  Colours are invariant, so isomorphic patterns have the same image set and `canon` is canonical; lines outside all members are interchangeable. Automorphisms preserve the classes, so `auts` finds all of them.
  Members of 5 lines are allowed. `d < len(s)`, `two <= 1` and `sc + two <= cap` are necessary conditions. The root degrees are complete up to the stabiliser of r. With smin, one root per orbit and one lone line suffice.
  Lemma 2 gives ceil(28/6) = 5 for n3 = 10, y = 6, and no less for n3 = 8, 9.
- **D4** each clause is true in every real graph: exact number of edges of H, top5 as an upper bound through one-sided variables, marks, joins to root points (fixed by the ball), H-degree of root points from rd. `enc4` with lo = 2 stays exact
  (the count of joins does not depend on lo), and the hook covers all pairs of lines except two ball lines, which the ball fixes.
- **D5** correct. The kept generators fix every root point with f > 0 and each size-4 block as a set; both properties pass to products, so the lex-max argument works on the group they generate.
  The string (ge, P) contains neither X nor marks. Twin exchanges change only X and fix S, r and the ball names; which mark is first changes only m, n. So the three choices can be made one after another.
- **Bookkeeping** correct. With 26 rows in 3..5: sum 94 and at most three 5s gives exactly the four sequences claimed; sum 96 and at most two 5s gives exactly the three of the second cell. 3*20+4*8 = 92 = 94-2; 3*24+4*6 = 96.

## Tests with own code
| test | result |
|---|---|
| `patterns`: `confU.meets`, y = 2..8, against a labelled count without isomorphism: sum of y!/Aut = labelled count, and representatives pairwise non-isomorphic by all y! renamings | all equal; y = 8: 1448 patterns = 25,926,107 labelled; y = 6: 78 |
| `cases`: every root degree of every pattern, own orbits and own ball count | 21897 and 965 exactly; 48 further (M, y, mark, smin) lists equal |
| `graphs`: 734 real graphs (parts of W(3), GQ(4,2), published certificates and duals; M = 20..30, y = 2..8), 844 cases, about 110 graphs through the smin list; 16 graphs with M = 26, y = 8, mark = 1 | own case always in the list; graph satisfies the CNF without and with symmetry breaking (own generators, own lex-max, own X and marks); all 4197 admissible marked pairs accepted; **0 lost** |
| same graphs, wrong data (one edge more, top5 one less, inadmissible pair, one meeting dropped): about 9300 | all refused |
| `near`: published (26,28) graph with 92 edges, columns 3x20,4x8, i.e. the H of the main cell at its true edge count | in the list; accepted with mark = 0; with the pair clauses UNSAT, as it must be (it has no admissible pair); accepted again when only those 78 clauses are removed |
| `indep mix`: own incidence encoder against encU, random listed cases at 78..90 edges | 23 both SAT, 74 both UNSAT, 0 disagreements, 12 undecided by one or both (10-15 s limit) |
| `indep prod`: the same at the production edge counts | mark = 1: 40 of 41 cases refuted again, 1 timeout of mine; mark = 0: 18 of 22, 1 timeout of mine, 3 timeouts of both (20-40 s limit). No SAT |
| `plant`: cases of real graphs, nothing fixed, both encoders | own 21 SAT, 6 timeouts; encU 17 SAT, 10 timeouts; 0 UNSAT |
| `mutants`: ten wrong encoders or lists | all ten caught (two only once in about 40 graphs: "3 members per line", "never on the third") |

The refutations of `indep` are plain CaDiCaL answers without checked proofs.

## Runner
- `i::n` covers the list; `--check` rebuilds the full list and every CNF. On a small cell it said INCOMPLETE for missing rows and for an altered hash, and gave exit code 1.
- `s VERIFIED UNSAT` needs CaDiCaL exit 20 and that exact line from `cake_lpr`. Satisfiable cases were recorded as SAT, a slow case as TIMEOUT, and neither counts.
- Production CSV: all 2142 rows belong to listed cases, all distinct; 25 of 25 sampled hashes reproduced.

## Remarks (none affects soundness)
1. `--check` does not run proofs again; it trusts the verdict column. A resumed run skips verified rows without comparing the hash, so the final `--check` is essential.
2. `encU.build` raises an exception if the root degrees alone exceed the edge count. This cannot happen for the two cells (at least 28 and 10 left).
3. `enc4` orders twin lines even with `sb=False`. My first test run reported 4 graphs as lost for this reason; the error was in my test (twins unsorted), and the same graphs pass after the correction.
4. PROOF5 D5 could say in words that both kept properties pass to products of generators.

## Not checked
- The claim that only these degree pairs remain for the cells (zar's LP), and the binaries `cadical` and `cake_lpr`.
- `enc4.py` was read again with the new parameters, not tested again alone. Files of PROOF3, PROOF4 and `enc42.py` were not reviewed.
- Only 58 of the 22862 production cases were refuted independently. No graph with 94 (or 96) edges exists to plant, so the true cells were tested only by the near miss above and by smaller edge counts.
- The full `--check` of either cell.

## Addendum: Lemmas D0 and D6 (g8-e dd42f6de), read by the g8-b thread itself, not by a separate agent

- **D0.** Correct. Deleting the size-2 column and a row of degree 3 on it removes 2 + 3 - 1 = 4 edges; 90 > 89 >= ex(25,28). It needs row degrees >= 3 and the input bound ex(25,28) <= 89.
- **D6.** Correct. With row degrees 3..5 and t <= 3 rows of degree 5 there are 10+t rows of degree 3; u, v add at most 2, so n3 <= 15 in H. Lemma 2: a line-count a at a point of degree d contributes a(2(d-3)+a-1) >= 2a - 2[d=3],
  so the eight scores sum to at least 2(32-15) = 34 and one is >= 5; it is <= 6 by the cap (no root point has degree 2 by D0).
- **Any root.** `encU.build`/`place` use r only through the members of S that contain it; nothing uses that r has the largest fan. The kept generators map each size-4 ball line to itself, so D4, D5 hold as before. enc4, encU, confU, run4, runU are byte-identical to the frozen files.
- **Case list.** `refereeU_d6.py` enumerates the orbits of (root line, degrees) under all renamings fixing the pattern with its own code: 148 orbits for the 11 patterns of dd42f6de and 195 for the 14 patterns of 31170ba6, each pattern equal to `runW.allcases()`.
- **Checker.** `runW.complete` counts a pattern only if every one of its cases is verified with a regenerated hash and no SAT row exists. No planted-graph test of the runW route was run by me.

### Lemma D7 (g8-e a1030bb6, `encV.py`, `runV.py`), also read by the thread itself

- **Statement.** Correct. r is a size-4 line of largest score B, so 5 <= B <= 6 by D6 and the cap, and r is one of the listed roots up to renaming. score(l) = fan(S,l) + 2*excess(l) <= B gives excess(l) <= floor((B - fan(S,l))/2).
- **Clauses.** ge[v,3] for every point off the root is D0. Ball lines: `ball` and the size-3 blocks of `enc4.Ball` are in the same order (root point by root point, size-4 lines first); the block holds the three points off the root, and the excess of the root
  point is subtracted. Outside lines: they contain no root point, and z may be true exactly when X and ge are, so the bound removes no graph. A bound below 0 gives the empty clause, a bound of at least the number of literals no clause.
- **Symmetry.** Each added statement is about H, S and a named size-4 line. The kept generators fix every size-4 ball line as a set, and twins have equal fan and therefore equal bound. So the added clauses hold for every numbering in the group.
- **Case list.** `refereeU_d6.py V`: 195 orbits for the 14 patterns, equal to `runV.allcases()` pattern by pattern.
- **Tests.** `testV.py 777 8 grow`, `testV.py 778 8 gq` (new seeds): 16 planted graphs, none wrongly refuted; 13 with a smaller root and a broken bound, all UNSAT.

### Lemma D8 (g8-e 0724dfc3, `runV.void`), also read by the thread itself

- **Preference.** In D7 any line of largest score may be the root, so one may take a line that meets another size-4 line whenever one of these has score B. If none does, the root r is a lone line and all meeting lines have score <= B-1. The CNFs do not use the preference.
- **Count.** H has 92 edges on 26 points, so the excess over degree 3 is 92 - 78 = 14. Every point is on some size-4 line or free; free points have excess <= 2; a point on several lines is counted several times, which only raises the bound. So the inequality is a valid upper bound; where it is below 14 the case is impossible.
- **Own count** (`refereeU_d8.py`): of the 195 cases exactly six are void, each with bound 12 < 14, the same six as `runV.void`: roots 3345 and 3444 of `01 02 13 24 35 45`, `01 02 13 24 35 46 56`, `02 13 24 35 46 56`. PROOF5 names only the last two patterns; for the first the
  void cases are not needed if they are also verified under V.
- **Rest of the change.** encV and the frozen files are unchanged; `complete` leaves out exactly the void cases.
