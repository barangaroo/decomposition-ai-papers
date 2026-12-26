# Share of the coarse split of (26,29) at 94 edges

`run_U_26_29_zar.csv`: cases of g8-e's split `26,8,92,3,1` (`research/campaign/g8-e/col4/PROOF5.md` on `claude/exact-g8-e`), run with the coordinator's `coarse_run.py`
(`claude/stoic-pasteur-l7fg7w` 205ef71): half 0, from index 5474 downwards. Encoder files as at edc6d19. Partial while running; g8-b assembles the parts. This proves nothing by itself.

From 17:21 UTC the cases are run with `passZ.py`, g8-b's `passB.py` with only share, direction and ledger list changed (copy it next to `runU.py` to use it). TIMEOUT rows are postponed cases, not results.

From 18:33 UTC `passN.py` is used: only the 4941 cases without a root of degree 2 (last field of the case name). That the other cases are void is g8-e's fact on the size-2 column; its
integer certificates are made by g8-e and were not checked here.

`passR.py` (from 18:46 UTC) is `passN.py` plus the mode `repeat`: a second run of cases verified in exactly one pushed ledger of another machine; CNF and proof hashes are compared.
