# (28,30) at 101 edges: partial

Taken over from thread g10-c (claude/exact-g10-c f7012a5, `research/campaign/g8-m26-29-lp/`), whose LP certificates cover all but the 6 degree pairs in
`pairs_28_30_101.txt`. `farkas_28_30_101.jsonl` and `ad_28_30_101.csv` close pairs 0 to 4 (0-based). **Pair 5 (thread g8-c) is open.** audit_gaps.py with the certificates of g10-c: 16631 of 16632 pairs checked, 0 bad, 112 SAT-refuted types used, 1 named gap.
The root type "degree-5 row, 3:3.4 five times" was never refuted (checker stopped twice); pairs 3 and 4 were closed by other root types.
