# (26,33) and (27,32) at 103 edges, with strictly proved inputs only

`inputs.csv` = column strict_bound of thread g8-d's status.csv (732d3fb) for the 182 table cells, plus (22,26)<=78, (23,25)<=78, (25,34)<=102, (26,36)<=109. If both cells fall they are **proved**, not implications; g8-d's
chain needs them for (27,33), (28,33) and (28,32), (29,32).

| cell | degree pairs | with LP certificate (`pairfar_*`) | left (`pairs_*`, 0-based lines) | live root types of a degree-4 column |
|---|---|---|---|---|
| (26,33)@103 | 5490 | 5487 | 3 | 10, 9, 2 |
| (27,32)@103 | 15030 | 15025 | 5 | 35, 35, then see `live_*` |

Every pair here has columns of degree 4, so refuting **all** live types of that class closes the pair. `live_M_N_103_L.txt` lists the live types of line L after the LP steps.
## Run
Copy the code `../lp/*.py` and the files of this folder into one working folder at the same depth (or put this folder's files into a copy of `../lp`), then

    export G8BOUNDS=$PWD/inputs.csv SCR=/some/scratch/s        # SCR must exist
    python3 rootkill.py 26 33 103 LINE col 4 SECONDS JOBS live_26_33_103_LINE.txt     # SAT + cake_lpr, appends to ad_26_33_103.csv
    python3 adaptive.py 26 33 103 --jobs 1 --lines LINE                             # writes the final certificate to farkas_26_33_103.jsonl
    gunzip -k pairfar_26_33_103.jsonl.gz ; cp inputs.csv assumes_26_33.csv ; python3 audit_gaps.py 26 33 103 4

About 1.8 GB per job. A line of the log that does not say `s VERIFIED UNSAT` is still open. cake_lpr has a 1500 MB heap (run_rooted.py); proofs of about an hour need more.
**Known answer:** `../../outer/`: (25,34)@103 with G8BOUNDS=../../outer/inputs_all.csv, line 0, `row 3`, one live type `3:4.5 3:4.5 4:3.3.4`: s VERIFIED UNSAT in about 20 s.
