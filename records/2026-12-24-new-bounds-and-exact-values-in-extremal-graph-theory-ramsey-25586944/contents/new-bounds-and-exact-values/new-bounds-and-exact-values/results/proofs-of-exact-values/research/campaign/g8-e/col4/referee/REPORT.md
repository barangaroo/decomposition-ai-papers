# Referee report: col4 (PROOF.md, enc4.py, run4.py, test4.py, decode.py)

**Verdict: no unsound constraint and no missing root type found.** I could not produce a false refutation. enc42/run42/PROOF2 and the origin of the
pair lists (zar's LP) are not covered.

## Proof (by hand)
- Lemma 1 correct. Range of f (0..d-1), sum f <= y-1, ball size 4+sum(2(d-1)+f) and multiplicities are all necessary conditions, so `types` is a superset.
- Lemma 2 correct. d>=4: q(2(d-3)+q-1) >= q(q+1) >= 2q for q>=1, and 0 for q=0. d=3: q(q-1) >= 2 max(q-1,0) for q=0,1,2,3. Then 2I + 2max(4y-I-n3,0) >= 2max(4y-n3,0). Rounding up is right (integer scores).
- Lemma 3 correct. X-lines may contain second-level points (at most one per root row, forced by the joins, not assumed), never root points. Pairs on size-3 ball lines
  get a strict "one third point"; pairs elsewhere are released by S. Count: 2deg + q = 2lo + 2*sum ge + X-lines + bv gives exactly the bound 2hi + NL + bv.
- Lemma 4 correct. The string uses only ge and P, not X, so naming X-lines after choosing the numbering is legitimate. Skip rule and clause form agree with Lemma 5 of ../PROOF.md.

## Tests (own code)
| test | result |
|---|---|
| `exh.cpp` exhaustive backtracking (no SAT) = complete truth for 9 types with M=20..23; `compare.py`: enc4 on every (R,y) in a box around it | 490 cases, 49 realisable: SAT exactly on those, 0 timeouts, 0 mismatches |
| (not covered exhaustively: M=22,23 types with small load and spare outer points, and M>=24 except the next line; y<=7, degrees <=5) | |
| the same, type 5.0 3.0 3.0 3.0 at M=24 (degree 5) | all 12 realisable SAT; 22 sampled others UNSAT |
| `planted.py`: 28 published graphs (either orientation) | 59/59 planted types SAT |
| `planted.py`: random parts of W(3) (44) and of published graphs (2) | 88/88 planted SAT |
| `gqdel.py`: W(3) minus partial ovoid and lines; GQ(4,2) minus points | 49/49 planted SAT |
| the same graphs with M<=25, nothing planted, symmetry breaking on | 10 SAT, 4 timeouts (20 s), 0 UNSAT |
| every realisable graph above: its types are in `types`, one of them is in `roots` | yes |
| `gens.py`: 13,998 generators of 353 balls (283 with mixed line sizes on a root) | all involutions that fix the typed ball |
| `audit.py`: `types` = brute force (15 pairs); smin <= exact minimum by DP (400 pairs); `roots` = own list for 4 pairs, incl. 4^13 3^11 y=4 (9 types) | ok |
| `CardEnc.equals`, n<=7, all bounds, negated literals | exact |

Pair 4^13 3^11, y=4, with my own line-variable model (`lv.py`, `indep.py`; its two satisfiable controls are SAT):
4.2 3.0 3.0 3.0, 3.2 3.1 3.0 3.0, 3.1 3.1 3.1 3.0, 4.0 3.2 3.0 3.0 and 4.1 3.1 3.0 3.0 are UNSAT (5 of 9). The first two are also empty by exhaustive search without SAT (`exh24.log`).
Not re-refuted independently: 4.0 3.1 3.1 3.0, 4.1 3.0 3.0 3.0, 4.0 3.1 3.0 3.0, 4.0 4.0 3.0 3.0 (not tried).
These rest on enc4 + cake_lpr.

## Runner
's VERIFIED UNSAT' needs cadical exit 20 and that exact line from cake_lpr run on the CNF file; no path avoids it. Cut proof, empty proof, missing CNF and a satisfiable CNF are all rejected;
a realisable case gives SAT, a short limit TIMEOUT. The 28 rows finished when checked have hashes that the present enc4 reproduces. Binaries match SHA256SUMS.

## Issues
1. Low: a resumed run4 skips rows already verified without comparing cnf_sha, so rows from an older enc4 would survive. Use `check4.py --hash` for the final count (without --hash it does not notice).
2. Low: giving the same pair twice in one run4 call makes two threads share file names. It can fail or hang, but cannot create a false verdict for another CNF.
3. Low: if cake_lpr dies before opening its FIFO, run4 hangs (liveness only).
4. Cosmetic: PROOF.md, Lemma 3: "they contain no point 0..3" is by definition of these lines; the reason that NL = y-1-sum f could be said in a sentence (no line meets the root line twice).
5. Scope: test4.py uses random graphs of M >= 15 only by filter; no real instance with M < 20 can exist, so tight cases were barely covered there. The exhaustive test above fills this gap up to M=23.

During the test one of my own searches used 9.5 GB and was killed by the memory limit; the production processes were still running afterwards.
