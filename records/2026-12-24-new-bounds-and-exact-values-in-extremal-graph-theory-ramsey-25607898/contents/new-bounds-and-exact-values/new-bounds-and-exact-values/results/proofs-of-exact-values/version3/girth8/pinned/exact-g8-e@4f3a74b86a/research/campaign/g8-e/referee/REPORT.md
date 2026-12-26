# Referee report, thread g8-e

Verdict: **no soundness error found** in the lemmas, the encoder or the runner. The result is **not complete yet**: when this
was written only root S17_25_16 had rows (883 of 885 cases), and the other three roots had none. The three rule-based roots are also conditional
on the g8-d bounds ex(17,18)<=52, ex(18,18)<=54, ex(18,19)<=56, ex(18,20)<=58, and ex(19,21) on ex(19,20)<=60. These were taken as given; no
g8-d certificate is in this checkout.

## 1. Written proof (read line by line)
- Lemma 1: correct. Edge change 2-|c|-1 >= 0, (i), (ii), distinctness and termination checked. The system has exactly n lines.
- Lemma 2: correct. Every use satisfies n > k+1: (18,24..27) k=17; (19,26) k=19; (19,23),(19,24) k=20; (17,n>=19) k=16; (18,n>=20) k=18.
  The step 18 -> 19 columns with k=18 would NOT satisfy it, but ex(18,19)<=56 is a direct input, so nothing is missing. (19,21) is correct.
- Lemma 3: correct (F, G, and (t+2)(t+1)/2 >= 1+2t, all monotone in L' >= L and W' >= W).
- Lemma 4: correct (average bound, D range, degree cap, block clauses).
- Lemma 5: correct. All listed maps are involutions in H, one maximal numbering serves all of them, and dropping the second copy of a pair is valid.
- Lemma 6: correct for systems with exactly n lines. Table ranges recomputed: 3:5 -> 18..22 with +18; 2:6 -> 18..23 with +16;
  3:3 -> 23..25 with +17 (needs ex(18,23)<=63, i.e. root S18_23_18); 2:8 -> 18..25 with +18. All match. No circular dependency.
- 2L+W-1 = 65, 64, 63, 69 checked.

## 2. Encoder (read) : matches the proof
Diamond, F, G, totalizers, gamma, degree cap, one-sided counters (o_k -> at least k+1; both clauses right), r/q definitions, rule clause,
lex-leader and block swaps are as described. Every rule/counter clause is satisfied by the exact values of a real system.

## 3. Runner (read)
Own cover enumeration equals `run_cert.cover` for all four roots: 885, 1267, 1116, 1311 cases (`audit.py`).
The verified verdict needs cadical exit 20 AND a whole output line `s VERIFIED UNSAT` from cake_lpr run on that CNF file. cake_lpr was given a truncated
proof, an empty proof, a CNF with a clause removed and a missing CNF: it never printed that line (it exits 0 each time, so testing the text, as done, is necessary).
Binaries match SHA256SUMS. `rehash.py`: 40/40 random finished CNF hashes regenerated; 8/8 small proofs reproduced with the same hash and accepted by cake_lpr.

## 4. Independent brute-force test (`brute.py`, `compare.py`, `runall.sh`, log `runall.log`)
All systems on m points up to isomorphism, from the definition only: 25, 80, 299, 1533 for m=5..8. For m<=6 the labelled counts agree with a
second direct enumeration (719; 14796). (L,W) = the Pareto frontier, each point +1 in L, +1 in W, and slack points; 13 rule settings; all D and all partitions.

| m | possible cases | run | expected SAT (all of them run) | mismatches |
|---|---|---|---|---|
| 5 | 2288 | 2288 | 102 | 0 |
| 6 | 4914 | 2500 | 261 | 0 |
| 7 | 9425 | 2500 | 373 | 0 |
| 8 | 17160 | 2500 | 791 | 0 |

Every existing-system case was run, so there is no false UNSAT in this family. UNSAT cases for m=6..8 were sampled.
Sensitivity: seven one-line mutants of the encoder (cap D-1, gamma+1, F bound-1, swapped lex, rule A-1, wrong q, no diamond clauses) all gave
mismatches (164, 58, 6, 69, 1, 7, 2 of 500).

## 5. Production-size planted test (`planted.py`)
GQ(2,2) plus ovoid points (m=17,18,19), 18_3 and 19_3 configurations, 3x6 grid, random systems, with production rule strings, --gamma and
symmetry breaking, P fixed to a lex-maximal labelling: 71 + 355 runs, 0 mismatches (SAT at own (L,W); UNSAT at L+1, W+1 and with a violated rule).
This does not test the labelled clauses with P free at production size.

## Issues
1. MEDIUM (audit, not soundness of the maths): `check.py` writes the S19_25_20 rows to certified.csv even if S18_23_18 is incomplete, although rule 3:3 needs
   ex(18,23)<=63. deps.csv records the string, nothing enforces it. The g8-d inputs are likewise only strings.
2. MEDIUM (completeness): the claim is not yet proved; see the counts above. Run `check.py --hashes all` at the end: with the default `--hashes 0`
   check.py trusts the CSV, and run_cert.py skips finished rows by (D, parts) only, without comparing args or encoder version.
3. LOW (wording): with rules, the CNFs refute only systems with exactly n lines (all that Lemma 1 needs), not S_m(L,W), which allows more lines.
   The table header "no such system" overstates this for the three rule-based roots.
4. LOW: ex(19,21)<=63 is claimed in PROOF.md but check.py neither derives it nor records its dependency.
5. LOW: proof_sha/proof_bytes can describe a prefix if cake_lpr closes the pipe early. The verdict is not affected.
6. COSMETIC: the encode_pts.py usage text mentions `--eqL`, which does not exist. An A or B of 0 in a rule would index counter[-1] (not used).
