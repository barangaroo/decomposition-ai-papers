# (26,29) at 94 edges, girth 8: the coordinator's part of the coarse split

Cell 26,8,92,3,1 of g8-e's PROOF5 (21,897 cases), run from the far end of the list. Partial: the ledger grows, nothing is claimed from it.
- `coord_U_26_29.csv`: rows in the format of runU.py. The encoder files are those of g8-e at edc6d19, unchanged.
- `coarse_run.py`: driver for sharing the list over machines.
- The rows are written in list order, so a slow case holds back finished ones; the times per case were taken on an overloaded machine.

From 17:25 UTC on this machine runs `passC.py` (runU.py's own functions, so the same CNFs and rows): first pass with 300 s per case, skipping what the other three machines have pushed; then share 3 of g8-e's `hard_26_29.csv` and its own timeouts, whole, 4 h limit. The first 2,339 rows are from `coord.py` with a limit of 7,200 s. One run per case first; the second run on another machine comes afterwards.
