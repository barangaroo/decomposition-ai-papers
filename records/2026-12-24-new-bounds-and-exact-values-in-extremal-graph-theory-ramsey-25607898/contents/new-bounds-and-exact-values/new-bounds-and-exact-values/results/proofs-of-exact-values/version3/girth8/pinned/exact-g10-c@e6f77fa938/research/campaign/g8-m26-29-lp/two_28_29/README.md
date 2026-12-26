# (28,29) at 99 edges: refuted, given 58 bounds
**ex(28,29) <= 98 for girth >= 8, as an implication** from the 58 bounds in `bounds/minimal_28_29.csv` (= `../assumes_28_29.csv`). They are not proved here. The audit thread reports (23 Dec) that 57 of them are in the strict chain; (26,29) <= 93 is not yet.
One command checks the whole cell: `AUD=<lp-referee of claude/exact-audit 429df03> python3 check.py` (about 5 minutes). Result here: all 13552 degree pairs, PASS.

- 13550 pairs have LP certificates (`../pairfar_28_29_99.jsonl.gz`, `../farkas_28_29_99.jsonl`; `../audit.py`, integers only). This includes pair 0 (rows 3x15,4x11,5x2; columns 3x17,4x12), which also has a two-sided proof here.
- Pair 1 (rows 3x14,4x13,5x1; same columns): `maxtwo_28_29_99_1.json.gz`, 292 steps, 14 CNFs. Longest 679 s.
- Pair 2 (rows 3x13,4x15; same columns): `maxlive_28_29_99_2.json.gz`, 131 steps: 27 CNFs of the plain kind (longest 640 s), 103 LP steps, and one step Q of g8-c's `maxlive.py`.
All verdicts are `s VERIFIED UNSAT` from `cake_lpr`. `maxlive_28_29_99_2.csv` holds three step-Q CNFs; each of them alone would have closed the pair, and the proof uses the first.

**Step Q** (`../maxlive.py`, copied from claude/exact-g8-c 16fa0fb; proof in g8-c's `MAXLIVE.md`) adds to the CNF that every vertex has a type that is still possible. The three types had no answer in 900 s or more without it and need 1.4 to 3.1 s with it.
g10-c read that proof and the function `live` on 23 Dec and found no gap. Test here (`../maxlive_realtest.py`): real girth-8 graphs with all degrees 3 or 4, (24,24), (24,28), (26,28), (29,30) with 80, 87, 92, 103 edges, rooted at a row and at a
column of largest w, live lists = their own types (plus up to 3 others on the root's side): 8 of 8 CNFs satisfiable. No second referee has read step Q yet.

State of checking: the audit thread replayed pairs 0 and 1 with PASS and is repeating the 14 CNFs. Pair 2 has run on one machine only.
Files `two_*` are the proofs of pairs 0 and 1 in the format of `../twoside.py`. For pair 1 both `maxsat_*_1_0.csv` and `maxsat_*_1_1.csv` are needed.
