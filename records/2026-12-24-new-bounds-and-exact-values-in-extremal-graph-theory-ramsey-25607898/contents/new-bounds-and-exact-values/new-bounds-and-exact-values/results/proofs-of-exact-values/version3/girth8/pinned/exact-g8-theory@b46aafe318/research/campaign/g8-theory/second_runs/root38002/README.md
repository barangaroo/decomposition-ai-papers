# Root 38002 of (27,28) at 77 edges, girth 10: two branches for g10-b

`branch.py` of claude/exact-g10-b 559a034, g10-theory code c29d631, START = [[5,0],[9,0],[3,k]] for k = 1 and 2 (3 and 4 are at g8-d), 60 s per case, file `OUT5090_3k.jsonl`. Start line equal to g10-b's: 70893 configs, 1546 refuted before, 509 live, root CNF 24b87af6d8048eb3.
A branch counts only when its log says BRANCH COMPLETE. Complete: k = 1 (25 cases).
Branch k = 2 is shared (g10-b's plan). In `OUT5090_32.jsonl` complete: [4,4] 13 cases, [4,8] 38, [4,9] 1, [4,10] 13, [4,11] 64, [4,12] 13. Of [4,5]: every value of column 6 is complete here except [6,2] (g10-b), [6,5] (g10-d), [6,7] (g8-d). [4,6] and [4,7] are partial here (g10-d). Checked with `branch.py` (BRANCH COMPLETE for 8 to 12)
and with `cover.py`, an own check that below each of these every value of the branching column occurs and every leaf is verified.

Two pieces taken over from g8-e (both files start as a copy of its `OUT52_90.jsonl`, 4f3a74b, 723 cases), both BRANCH COMPLETE and confirmed by an own coverage check:
`OUT5290_37_40_60_102.jsonl` = [[5,2],[9,0],[3,7],[4,0],[6,0],[10,2]], 27 cases below it; `OUT5290_37_40_60_100_78.jsonl` = [[5,2],[9,0],[3,7],[4,0],[6,0],[10,0],[7,8]], 14 cases below it.
`OUT5290_722_112.jsonl` = [[5,2],[9,0],[3,7],[4,0],[6,0],[10,0],[7,2],[8,2],[11,2]], BRANCH COMPLETE (732 lines with the copied start); g8-e finished the same part at the same time.
Files `OUT5r_<i>.jsonl`: part i of g10-b's `parts_rest.json` (ce2f01a8), i = 146 down to 71 here, the rest at g10-e, zar-sweep and g8-d.
Parts 146 to 71: all 76 BRANCH COMPLETE, 89 cases, each verified; own coverage check: no gap (23 Dec 21:31 UTC).
Files `OUT5s_<i>.jsonl`: part i of `parts_rest2.json` (g10-b 7b8a07a1).
Files `OUT5n_<i>.jsonl`: entry i of g10-b's `open_now.json` at 0cc015d2.
