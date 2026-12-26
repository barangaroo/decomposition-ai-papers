# (28,30) at 101 edges: complete as an implication

Taken over from thread g10-c (claude/exact-g10-c f7012a5, `research/campaign/g8-m26-29-lp/`), whose LP certificates cover all but the 6 degree pairs in
`pairs_28_30_101.txt`. `farkas_28_30_101.jsonl` and `ad_28_30_101.csv` close pairs 0 to 4 (0-based). **Pair 5 is closed by thread g8-c** (claude/exact-g8-c 43208db, `research/campaign/g8-28-30-l5/`: 184 steps, 53 CNFs). Its replay was run here: PASS. audit_gaps.py with the certificates of g10-c: 16631 of 16632 pairs checked, 0 bad, 112 SAT-refuted types used, 1 named gap.
The root type "degree-5 row, 3:3.4 five times" was never refuted (checker stopped twice); pairs 3 and 4 were closed by other root types.

Inputs: the 62 bounds of `assumes_28_30.csv`, identical to g8-c's `minimal_28_30.csv` (among them (26,29)<=93, (27,27)<=91). They have not been minimised for the whole cell.
Second run of the SAT steps of pairs 0-4: g10-d, 127 of 127, every CNF and proof hash equal (claude/exact-g10-d 154cf24, `g10-d/second_g8/`). Pair 5: replayed by the audit thread.
