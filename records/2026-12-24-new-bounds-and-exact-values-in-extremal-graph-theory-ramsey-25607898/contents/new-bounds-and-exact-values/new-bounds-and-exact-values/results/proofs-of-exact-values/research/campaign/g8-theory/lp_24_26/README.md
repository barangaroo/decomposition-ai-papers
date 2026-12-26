# (24,26) at 83 edges: reduction to 12 degree pairs

Method and code: thread zar, `research/campaign/g8-hard/` on `claude/exact-zar` (steps 1, 2, 4a, 4b of its README; refereed there). Here only its programs were run.
- `pairfar_24_26_83.jsonl.gz`: integer Farkas certificates for 3068 of the 3080 degree pairs. `gaps_24_26_83.txt`: the 12 pairs without one.
- `assumes_24_26.csv`: all input bounds (table values of smaller cells, (22,26)<=78, (23,25)<=78); `minimal_24_26.csv`, when present, a smaller sufficient set.
- `audit_gaps.py`: zar's audit.py, changed only to accept exactly the named gaps. Copy the files of this directory (unzipped; gaps as `pairs_24_26_83.txt`;
  empty `farkas_24_26_83.jsonl`; `ad_24_26_83.csv` with a header only) next to zar's code and run `G8BOUNDS=assumes.csv python3 audit_gaps.py 24 26 83`
 . Result: 3068 certificates checked, 0 bad, 12 named gaps.

**This does not prove ex(24,26) <= 82.** It shows: under the inputs, a graph with 83 edges has one of the 12 listed degree pairs.

Update: `farkas_24_26_83.jsonl` and `ad_24_26_83.csv` close the pairs with 0-based line numbers 3, 6, 7, 8, 9 and 10 of `gaps_24_26_83.txt` (adaptive.py;
for line 8, `rootkill.py` on the degree-4 column types). audit_gaps.py: 3074 of 3080 pairs checked, 0 bad, 135 SAT types used, 6 named gaps (0, 1, 2, 4, 5, 11: other threads).

**(24,26) <= 82 is complete** as an implication: thread g8-b merged all 12 pairs (claude/exact-g8-b e4c293b, 3080 of 3080 pairs by its report).
