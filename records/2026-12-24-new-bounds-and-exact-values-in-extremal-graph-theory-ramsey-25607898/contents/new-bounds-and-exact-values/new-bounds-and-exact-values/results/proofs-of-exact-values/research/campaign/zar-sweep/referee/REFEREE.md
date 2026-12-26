# Referee report: z(m,n;2,2) sweep, repository state aaf616d

**Verdict: PASS. No gap found in the argument, and no error found in the checker. The 39 upper bounds and 39 matrices in `settled.csv` hold, so the 39 values are proved.**
This is a verdict on correctness only. Novelty and the `published_*` columns were not checked.

## 1. Mathematics of METHOD.md: sound
- Start value: convexity greedy and deletion averages are correct. The row average is skipped at m=2, which only weakens the bound.
- Induction: for (m,n), m<=n, only smaller cells are used, or U(m,n)=e itself, which is already proved then. My checker raises an error on any undefined use; none occurred. m=n is fine.
- Sequences, reach, deletion and level-1 inequalities: correct directions. Size-0 columns admit extra (impossible) row types, which only relaxes the system. Size-1 columns are fine.
- Joint system: block bounds, flows and reach by class (including the -[j=j0] terms) are correct.
- Boxes and tree: correct. Branches with an empty box are vacuous, so nothing accepted there can harm.
- Double lex inside equal types: the largest-in-orbit argument is valid. It needs equal types to be contiguous, and both `few` and `deg` orders ensure this.
- Empirical: 780 best-known matrices (n<=40) and thinned copies with a zero row and zero column. No type was wrongly filtered in 1182 tests; all joint constraints including flows held in the 814 tests small enough to build.

## 2. check.py: no way found to pass wrongly
Remarks, not defects:
- It trusts the text of `satproofs.csv`; it does not rerun cake_lpr. I reran everything (point 4).
- "Standard library only" is not true for the SAT step, which imports `sattype.py` and python-sat.

## 3. Independent checker (`referee_check.py`): PASS
All 780 bounds rebuilt; equal to `check.py` output and to the committed `ledger_40.json`. Same counts: 4061 sequences, 3805 level-1 refutations, 305 pairs, 219 SAT leaves.
It follows check.py's row order, as instructed, and I had read check.py before writing it. It is a separate implementation, not a blind one.

## 4. SAT leaves: all 219 confirmed (207 are in the dependency closure of the settled cells, 97 of those with n>=25)
- Own encoder (`enc.py`: totalizers, one clause per rectangle, the same lex rule): 219/219 UNSAT, each proof accepted by cake_lpr.
  217 in the first run. Two hit the 900 s limit and were then proved with a different arrangement: (24,36,158) transposed, 20 s; (24,34,153) with another block order, 7 s (one transposed attempt at the latter was also cut off).
- Logged data: 219/219 CNF hashes and proof hashes reproduced exactly, and all proofs re-accepted by cake_lpr.
- Satisfiable side: on the type data of the 39 witnesses my encoder found a matrix for 35; (19,34), (20,38), (21,38), (22,35) hit 200 s.
  With each witness put in lex normal form and fixed, all 39 are SAT in my encoder and in `sattype.py` (both orders).
  A first version of this test gave 20 false UNSAT for `deg`. The cause was tie-breaking in my test script, not `sattype.py`.

## 5. Small cases and lower bounds: agree
- m,n<=9: ledger equals the exact value in every cell (own SAT search without types: SAT at z, UNSAT at z+1). Same for all n<=12. n=13 was cut off by time.
- Diagonal n=2..31 equals A001197(n)-1 (sequence quoted from memory). z=n+C(m,2) holds for every cell with n>=C(m,2).
- Ledger >= all 780 best-known matrices in the session's `lb2.json`, each rechecked; equality in 652.

## 6. Mutations: check.py behaves correctly
Eleven cells, eleven kinds of change, both checkers; they agreed on every mutant.
- Always rejected: dropped sequence, dropped pair, changed branch value, emptied child, dropped refutation, wrong final bound, negative multiplier, SAT label on an open leaf.
- Dropped or changed multipliers and shifted row indices: 311 of 396 rejected. The other 85 were accepted by both checkers, since the altered combination still exceeds its right side and remains a valid certificate.
- Removing, or altering the hash or verdict of, a SAT proof row: rejected.

## 7. Witnesses and settled.csv: agree
All 39 matrices valid; cells and values match `settled.csv`; ledger = z in all 39.
Nine rows say "upper published", but the ledger proves these bounds itself, so they do not rest on published bounds.

## Not checked
- Novelty, prior art, `published_*` columns, and search scripts.
- Commits after aaf616d (including 9 new lines in METHOD.md), apart from comparing the later `settled.csv` values with my ledger.
- cake_lpr itself and its build. It is trusted, as are Python and my own code.
- 19 cells with large m have only the start value; they are upper bounds, not claimed exact.
