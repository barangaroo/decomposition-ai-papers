# Referee report on PROOF5.md (confU.py, encU.py, runU.py, enc4.build hooks)

Verdict: **I found no false UNSAT.** I found no missing case, and no clause that a real H (or G) could violate. All differences I found are wording or are weaker than allowed, which cannot cause a false UNSAT. They are listed at the end.

Scripts and logs are in this folder, all named `U_*`. Every run used one process.

## 1. Lemmas D1–D5, checked by my own reasoning

- **D1.** Correct. In G, a line of H through u and v would close a C4 with {u,v}, and a common joined point w would close a C6. Only u and v lose a degree. G-degree ≤ 5 gives H-degree ≤ 4 for u and v. G-degree ≥ 3 gives H-degree ≥ 2, and only u and v can reach 2.
- **D2.** Correct. The ball count 4 + Σ(2(d−1)+f) = 20 + score holds for any d ≥ 1, so it holds in H for d = 2.
  - If u is on c, v is not in the ball. It is not on c or on a line through u, because u and v are not joined. It is not on a line through another point w of c, because then w would be joined to both. So score ≤ M−21.
  - A point of H-degree 2 is u or v, so at most one is on c, giving score + 1 ≤ M−20.
  - Fan = score − Σ2(d−3), so fan ≤ M−20 with no degree-2 point and fan ≤ M−21+2 = M−19 with one.
  - In code, `meets` is called with cap (mark) or cap−1 (no mark) and rejects fan > cap+1. That is fan ≤ 7 for mark and fan ≤ 6 for no mark, as stated. For y = 8 and y = 6 these bounds are never tighter than y−1.
  - `cases` uses `two <= 1 and sc + two <= cap`, which is exactly D2. It does not use the stronger bound for a marked point of H-degree 3 or 4 on c, which is weaker and therefore safe.
- **D3.** All conditions hold in H:
  - members are distinct sets;
  - two members share at most one line (else C4);
  - at most 4 members contain a line;
  - a member has at most 5 lines;
  - three pairwise-meeting lines go through one point (else C6);
  - a point on a member s has d ≥ |s|.

  I checked these code details:
  - The triangle test in `meets` (`nb[a] & nb[b]`) only tests triangles that use the new member. That is enough, because the parent pattern is valid and a triangle with two edges in the new member lies in it.
  - The `raw` dedupe happens before the validity test, which is safe because that test depends only on T when the parent is valid.
  - `canon` is a true canonical form. Colours come from an invariant refinement, and the minimum is over all renamings that number the classes in order.
  - `auts` returns all automorphisms on the used lines, with lone lines fixed.

  The smin argument (Lemma 2 with H = G, all degrees ≥ 3) is correct. With n5 ≤ 2 we get n3 = 8 + n5 ≤ 10, so smin = ceil(28/6) = 5 is valid for all three degree sequences. Lone lines are one orbit, and `lone[:1]` takes one of them.
- **D4.** I read every hook clause in `encU.build`. Each is true of a real H with any valid marking:
  - **Meetings.** Two outside lines: a common point if they meet, otherwise none. Outside line and size-4 ball line: they meet at one of the ball line's 3 non-root points, or at none. Two ball lines are left to the ball.
  - **Points on three or more lines.** A point on two lines of a member is the member's point. Members through r are skipped (fewer clauses).
  - **Marks.** Exactly one point each; m0 < m1; different; not joined; no point joined to both. The n variables are only forced to true and can be set to the true relation. Every point of H-degree 2, root points included, is marked (`hd(v,3)` ∨ m0 ∨ m1). A marked point has H-degree ≤ 4: there are unit clauses for root points of degree 5 and ¬m ∨ ¬ge[v,5] otherwise.
  - **Edge count.** I checked the algebra: Σge over the non-root points = edges − lo·M − Σ(d−lo) over the root points. Calls pass 92 for mark and 96 for no mark.
  - **Degree-5 count.** z ← H-degree 5. z ← marked ∧ H-degree ≥ 4, including marked root points of degree 4. Fixed root points of degree 5 are subtracted from top5. A root point of H-degree 5 cannot be marked. An empty clause appears only if fixed points exceed top5.
  - **enc4 with lo = 2.** I also checked the degree identity (joins = 2·deg + q_v) and the ge chain. The ball of a root point of H-degree 2 has one further line. Nothing in enc4 needs degree ≥ 3, only line sizes ≥ 3, which H has.
- **Changes to `enc4.build`.** The `counts`, `hook`, `lab` and `keep` parameters are the only changes since c706720. With default arguments the old behaviour is unchanged.
  - `counts=False` drops the per-degree counts.
  - The hook runs after `units` and before symmetry breaking.
  - `lab` restricts the X ordering to neighbours with equal labels.
  - `keep` filters generators.
- **D5.** Correct, in this order:
  1. The kept generators fix each root point with f > 0 and each size-4 ball line setwise. They are: point swaps inside a ball line; swaps of size-3 lines on one root point; swaps of equal-type root points with f = 0; outer swaps. Every hook clause is invariant under them. The hook mentions only `blk` sets, `rest`, the counts, the root degrees (equal for swapped root points) and the marks, which are symmetric. So the lex-max numbering exists.
  2. Twin names do not affect P or ge. Twins are outside lines whose transposition fixes S, which also preserves their relations to ball lines and r. Twin classes are equivalence classes and contiguous in `out`, so sorting is possible.
  3. Which marked point is first is chosen last, as the smaller number.

  `place` and `Ball` agree: big[j] ↔ ball[j], NL = len(out), and this is asserted.

## 2. Case lists, by my own enumeration up to isomorphism

`U_enum.py` and `U_cases.py` grow patterns level by level, using my own validity test written from the text. They canonicalise by brute force over all y! renamings (numpy) and take nothing from confU. `U_keys.py` canonicalises every confU case and checks the patterns that have no case.

| | mark: confU.cases(26,8) | no mark: confU.cases(26,6,mark=False,smin=5) |
|---|---|---|
| my patterns | **1448** | **78** |
| confU patterns | 1448, the same classes | 78, the same classes |
| cases | **21,897** | **965** |
| my expected cases | 21,897 (for each pattern, with confU's root) | 965 (all roots, score ≥ 5) |
| missing / extra / isomorphic duplicates | 0 / 0 / 0 | 0 / 0 / 0 |

For mark, 1393 patterns have cases. For the other **55 patterns** confU lists no case. I checked that for each of them confU's own root (largest fan) has no degree labelling allowed by D2, so the pattern cannot occur. The symmetry reduction of the root degrees therefore matches my orbit count exactly.

Logs: `U_cases_8.log`, `U_cases_6.log`, `U_keys_8.log`, `U_keys_6.log`. In `U_cases_8.log`, "missing 3056" counts only those 55 patterns, tried over all roots. It is not a real miss; `U_keys_8.log` settles them.

## 3. Planted graphs (`U_plant.py`, `U_gen.py`)

Graphs come from the symplectic quadrangle W(3) with points deleted, size-4 lines dropped and size-3 lines added greedily. Girth ≥ 8 is checked by my own BFS. The marked pair is valid by D1, sometimes after deleting a size-3 line to create a point of H-degree 2.

Joins are fixed in the lex-max numbering under the kept generators. The true marks are **forced** by unit clauses on m (I intercept the hook's `card` calls). Bad results: 0 in every run.

- **mark, joins fixed (120 graphs, `U_plant_mark_11/12.log`).** Forced true marks with top5 tight: SAT 120/120. Marks free: SAT 120/120. UNSAT 120/120 for one edge more, and for top5−1 with forced marks where top5 > 0. Meeting removed: UNSAT 119/119.
  - marked point of H-degree 2: 112
  - a degree-2 point on the root: 84
  - marked point on the root: 96
  - marked point of H-degree 4 with top5 tight: 28 (6 of them on the root)
  - point on ≥ 3 size-4 lines: 69
  - twins: 31
- **mark, nothing fixed, full solve (27 graphs, M = 22–24, `U_plant_free_5*.log`).** SAT 27/27, with marks free and no units. 26 had a degree-2 marked point, 7 twins.
- **no mark, joins fixed (50 graphs, `U_plant_nomark_41.log`).** True: SAT 50/50. Mutations UNSAT as expected. 28 had a point on three size-4 lines, 9 twins.
- **Case must be in the list.**
  - mark: 145 graphs with M ≤ 26, y = 8 and a valid marked pair (`U_plant_listmark_2*.log`). In 145/145 some root gives a case whose canonical key is in confU.cases(26,8).
  - no mark: 80 graphs with M ≤ 26, y = 6 (`U_plant_listnomark_3*.log`). 58 have a line of score ≥ 5, and every such root is in the 965-case list.

## 4. Independent CNF (`U_indep.py`, `U_indep_test.py`)

This is an incidence model of G itself, written from the statement only, with no enc4 or encU code:
- the named size-4 lines, the size-3 lines and the size-2 line, each of exact size;
- two lines share at most one point, and three pairwise-meeting lines go through one point;
- G-degrees 3..5, with at most top5 of degree 5;
- the root on points 0..3, the members, which lines meet, and the root H-degrees;
- symmetry breaking by double-lex only, on rows 4..M−1 and the size-3 columns.

Sanity: on 37 planted graphs, SAT 37/37 with incidences fixed. Full solve: SAT 35, timeout 2 (`U_indep_plant_6*.log`).

Re-refutation of random cases (seeded samples, `U_indep_mark_*.log`, `U_indep_nomark_*.log`):

| cell | sampled | UNSAT | timeout | limit |
|---|---|---|---|---|
| mark | 40 | **38** | 2 (cases 19750, 21685) | 50 s |
| no mark | 18 | **15** | 3 | 85 s |

There were no SAT answers.

**Several cases at once.** With the root degrees left free, one CNF covers every case of a pattern (`U_indep_pat_*.log`):
- mark: 4 patterns refuted, covering 8 + 11 + 28 + 8 = **55 cases**; 1 timeout at 50 s.
- no mark: 1 pattern refuted (4 cases); 2 timeouts at 90 s.

## 5. Small errors and remarks (none can create a false UNSAT)

1. PROOF5 D4 says "the sum of ge[v,k] over all v and k > lo is edges(H) − lo·M". There are ge variables only for non-root points, and the code correctly subtracts the root points' fixed part Σ(d−lo). The text should say that.
2. PROOF5 D3 does not mention that 55 of the 1448 mark patterns get no case because no degrees of their root satisfy D2. That is correct, and I checked it, but it is worth one sentence.
3. D2 is used only for a point of H-degree 2. The proven bound score ≤ M−21 for any marked point on c is not used. This is weaker and safe.
4. Hook pairs of two ball lines are skipped, and members through r are skipped in the three-line clause. Both left to the ball; fewer clauses, safe.
5. Housekeeping:
   - My `U_*` files in `referee/` were committed by someone else (commit 878d775). I committed nothing.
   - My imports refreshed `../__pycache__`.
   - I removed `referee/__pycache__`, which held only my files.

## Not checked

- The cake_lpr proofs and the completeness of `run_U_26_29.csv` / `run_U_26_30.csv`. These runs were still going: about 313 of 21,897 and 43 of 965 rows when I looked.
- `runU.py --check` and its hash regeneration.
- `testU.py` (not run).
- The core of `enc4.build`: refereed earlier, and I only re-read the parts that lo = 2 touches.
- My double-lex symmetry breaking is argued (a row-major potential increases under each sort), not machine-checked.
