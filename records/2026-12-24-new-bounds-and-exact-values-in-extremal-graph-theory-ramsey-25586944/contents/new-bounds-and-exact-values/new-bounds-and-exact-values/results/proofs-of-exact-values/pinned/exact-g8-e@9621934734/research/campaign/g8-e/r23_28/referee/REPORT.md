# Referee report on r23_28/PROOF.md

**Verdict: the statement holds; no gap found.** It was refuted a second time with an unrelated encoder and case split.

## 1. Proof by hand
Steps 1-6 are correct. Points checked: coincidences in the ball give C4 or C6; 23-20 = 3 outer points; a point of degree d on d size-3 lines is joined to
exactly 2d points; every joined pair outside c* has exactly one third point; edges 21+64 = 4+81 = 85, 28-9 = 19 further lines; LOW and k;
generators used preserve every degree, so they act within a case; one lex-largest numbering satisfies all lex clauses at once; skipping the later of two
mirrored positions is valid for involutions.

## 2. enc.py (`orbcheck.py`)
In all nine cases: exactly 106 fixed pairs (82 with a root point, 24 inside groups), all with the right sign; degree table 3^7 4^16; the counter of each
non-root point allows 2d and no other number (tested on initial and final segments of its row). Line and lex clauses: read, and tested in 4.

## 3. Independent refutation (`own.py`, `own_cert.py`)
Model: one variable per possible further line (triples of the 19 non-root points, none with two points of one group), with C4 and C6 clauses. I did not use
the suggested 23 x 19 incidence matrix. Split: orbits of the full star of one outer point, which wlog has the largest degree among outer points: 15 (degree 4) + 14 (degree 3).
The places of the degree-3 points are free variables. No lex-leader clauses. All 29 cases UNSAT, 0.2-6.1 s each; all 29 LRAT proofs accepted by cake_lpr.
Shared with the original: the ball (step 1), cadical, cake_lpr. The encoder itself is not formally verified.
Positive control (`own_control.py`: degrees relaxed to "at most", NL further lines): SAT with girth 8 for NL = 16 and 17 (6 star cases each) and NL = 18
(cases 0 and 7: 23 x 27, 82 edges; case 18 timed out at 60 s).

## 4. False-UNSAT test of enc.py (`planted.py`)
Only the degree table of enc.build is replaced by that of the configuration. 200 configurations (100 random greedy, 100 cut from the generalized quadrangle W(3),
12-15 further lines), seed 3: all accepted without symmetry breaking, and with it after climbing to a numbering no generator improves. In the 197 that had to climb,
the starting numbering was rejected, as it should be. The 14 models from 3 with 16-18 further lines were accepted too.
No test with the exact degrees is possible, since no such graph exists.

## 5. Orbits and re-run
Nine classes, recomputed with a complete invariant instead of a group closure; enc.orbits() has one representative of each.
certify.py re-run: all nine verified; CNF hashes, proof hashes and proof sizes equal cases.csv. gencheck.py passes. control.py re-run for NL = 16 only: as claimed.

## Issues
No fatal, major or moderate issue.
- Minor: PROOF.md says NL = 18 was not concluded. It is satisfiable (82 edges, girth 8), which makes the positive control stronger; worth adding.
- Minor: the CNF hashes depend on the installed pysat version (counter encoding); record it.
- Cosmetic: `fix` in enc.build is unused.
- Scope, already stated in PROOF.md: this is one root type only and does not give ex(23,28) <= 84. The other root types were not reviewed.
- Not checked: the "no case finished in 110 s" remark for `nosb`.

Reproduce: `own.py run WORK 60`; `WORK=.. own_cert.py`; `WORK=.. own_control.py 18 60 0 7`; `planted.py 3 200`; `orbcheck.py`.
