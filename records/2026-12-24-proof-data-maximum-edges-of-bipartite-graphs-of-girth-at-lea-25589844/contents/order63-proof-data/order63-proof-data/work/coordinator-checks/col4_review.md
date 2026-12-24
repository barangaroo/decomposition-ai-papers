# Outside review of the size-4-column encoding (g8-e, enc4.py and enc42.py)

23 Dec 2026. **Verdict: PASS, no defect found.** A second reviewer, who was to build an own model, stopped at a usage limit; the audit thread has since closed the same pair of (24,26) with its own encoder.

## Lemmas
I checked each lemma by hand.

**Lemma 1: holds.**
- A point (d,f) of the root line gives 3f + 2(d-1-f) = 2(d-1)+f further points.
- Two equal further points would close a C4 (same root point) or a C6 (two root points), so all are distinct.
- sum f <= y-1, because a second line meets the root line at most once.

**Lemma 2: holds.**
- sum_c score = sum_v q_v(2(d_v-3)+q_v-1), because f = q_v-1.
- For d >= 4 and q >= 1 the term is >= q(q+1) >= 2q.
- For d = 3 the term is q(q-1) >= 2max(q-1,0) for q = 0,1,2,3, so points on 0 or 1 size-4 lines give 0 on both sides.
- Hence the total is >= 2I + 2max(4y-I-n3,0) >= 2max(4y-n3,0). Averaging over the y lines gives a line with score >= ceil(total/y).
- For this pair the bound is 10/4, so smin = 3. The ball bound 20 + score <= 24 leaves scores 3 and 4 only.
- By hand that gives exactly 9 types (4 of score 3, 5 of score 4) out of 14, the same list as `roots`.
- An own enumeration, minimising the score sum exactly by dynamic programming over q instead of using the formula, gives total 10, smin 3 and the same 9 types.

**Lemma 3: holds, clause group by clause group.**
- Joins at v = sum(|l|-1) = 2d+q. With ge and dup giving weight 2 and the negated X literals, the count is exactly 2hi+NL+(q minus the X lines on v). The last term is 1 exactly when v lies on a size-4 ball line, which is `bv`.
- The third-point clause is true because all sizes are >= 3.
- Two different third points for u,v force a line of size 4. That line is either a ball line (skipped through `big`) or misses the root line (an X line, S).
- Every size-4 line that meets the root line is a ball line, so X lines contain no point 0..3. They may contain second-level points, and the code allows this because `rest` = second + outer.
- NL = y-1-sum f.
- The unjoined pairs fixed as units (root point against outside its lines; two points under one root point on different lines) are correct, since a join would give a C6.
- The degree multiset outside the root line is correct.

**Lemma 4: holds.**
- ge and P depend only on the numbered graph, and all other clauses are invariant under ball-preserving renumbering.
- The lex-largest numbering in the group is >= its image under every generator at once.
- X names are chosen afterwards and do not occur in the ordering string.
- The skip rule is valid for involutions: at the later mirrored position either an earlier position differs or the two entries are equal.
- The prefix clauses are satisfied by e_t = "the first t positions agree".
- All generators are involutions that preserve ball, types and root degrees. I compared them with my own set in every planted test case.

**A point outside the lemmas.** The lemmas use row degrees >= 3 only for the score bound. `smin` asserts this.

## Code
I found no clause that can remove a real graph and no missing root type.

**Files.** `enc4.py`, `run4.py`, `check4.py`, `test4.py`, `decode.py` and `run_24_27.csv` in the export were byte-identical to the branch when compared.

**Removals.**
- Dropping the third-point clause, or the "two third points" clause, is sound (it only weakens the CNF).
- My negative controls did not notice these two removals.

**Mutant that did not bite.** "Swap root points of unequal type" added no generator, because unequal types with the same number of lines have different block sizes and the size test skips them. It is an equivalent mutant, not a gap. The generator set itself is checked by exact comparison with mine.

**Harmless edge.** `build` raises ValueError from pysat ("Wrong bound") if fewer than 4 points lie outside the root line, or if a count exceeds its literals. That is a loud crash on tiny parameters, not a false UNSAT. It did not occur when building the 9 CNFs of this claim.

## Runs
All with my own code in a scratch folder. A few test scripts overlapped briefly before I serialised them.

**1. Planted real graphs in enc4 (`plant.py`, `t1.py`, sb=True)**
- Sources: random climbs, witness certificates in both orientations, thinned certificates, and thinned W(3,3) and its dual.
- Each system had its girth checked by breadth-first search. I used my own numbering, generator set and lex climb, then fixed P, T and X from the real graph.
- 906 rooted cases (234 + 165 + 507), 0 rejected. 553 had all degrees >= 3; 0 to 9 or more X lines occurred.
- In 575 cases outer points lay on X lines; in 795 cases some root types were equal.
- Ball numbering and generator set equalled mine every time.
- The score lemma and root-list membership held in all 221 systems with degrees >= 3.
- All wrong inputs were UNSAT: toggled join, non-lex-max numbering, changed degree sequence, y+1, y-1.

**2. Realizability of small degree pairs, own incidence SAT model against "some root type is SAT" (`eq.py`)**
- enc4: 2,094 pairs with 8 to 13 rows (506 realizable, 1,588 not), 0 disagreements.
- enc42: 2,290 pairs with 7 to 13 rows (506 realizable, 1,784 not), 0 disagreements.
- These use degrees >= 1 and all types, not `roots`.

**3. Mutation control (`mut.py`)**
- enc4: of 21 false strengthenings or negations, 20 made real graphs fail and 1 was an equivalent mutant.
- enc4: of 6 removals, 4 were noticed by the negative controls and 2 were not.
- The unchanged encoder rejected 0.

**4. The claim itself**
- `check4 --hash` regenerated all 9 CNFs with matching hashes.
- I re-solved all 9 with cadical through a FIFO into cake_lpr (heap 1500, stack 300). All 9 printed 's VERIFIED UNSAT'.

## Enc42
`enc42.py` and `PROOF2.md` appeared on the branch during this review. I checked the version of commit dd708a7; `enc42.py` was still identical at 78ef1a5. No error found.

**Types.** A root point (d,f,h) gives 2(d-1)+f-h further points, all distinct, with sum h <= z. The list is complete.

**Lemma 2.** It carries over unchanged. The score uses only degrees >= 3 and size-4 lines, and its proof never uses the size of the other lines.

**Root lists.** My own enumeration gives the same lists:
- rows 4^11 3^13, columns 2^1 3^19 4^6: 47 types, smin 4
- rows 4^11 3^13, columns 3^21 4^5: 12 types
- rows 4^11 3^13, columns 2^2 3^17 4^7: 123 types

**Degree count.** Joins = 2d + q4 - q2. With the H literals positive, the constant is +1, 0 or -1 for a ball line of size 4, 3 or 2. This is what the code has.

**Short joins.**
- The number of short joins outside the ball is exactly z - sum h.
- H never needs a root point.
- H on a pair of a size-3 or size-4 line is refuted by its third point.
- When NH = 0, requiring a third point for every pair outside the ball is correct.

**Symmetry.** Unchanged; only lines of equal size are swapped.

**Tests.**
- 883 planted cases (366 + 517; the 517 with all degrees >= 3), 0 rejected and all negative controls UNSAT. They cover z from 1 to 6 or more, 0 to 6 or more short joins outside the ball, and size-2 lines on root points.
- 2,290 small pairs agreed with my incidence model.
- All 10 false strengthenings were noticed. Of 2 removals, 1 was noticed; the other (H may have a third point) is sound and was not.

I did not run or re-check any (24,26) refutation.

## Not checked
- That 4x13,3x11 with columns 4^4 3^23 is the only degree pair needed for the cell (24,27)@85. The list from the LP was not reviewed, so this verdict covers the single pair only.
- Any (24,26)@83 result file, including the 12-type run that appeared on the branch during the review.
- `run42.py` and `check42.py` were read as diffs only, not run.
- An independent second encoding of the full 24 x 27 pair. The refutation still rests on the enc4 CNFs; my separate incidence model was used only up to 13 rows.
- Correctness of cake_lpr and pysat themselves, beyond the behaviour seen in these tests.
- The other parts of `../PROOF.md`. I used only its Lemma 5.
