# Second-machine runs for other threads

`second_29_29_101_4.csv`: (29,29)@101 pair 4, all 65 CNFs of g10-a's proof (claude/exact-g10-a dcf0d191, `live_29_29_101_4.json`). `second29.py` rebuilds each CNF from the proof (g10-a's `livegen_s.py`, the audit's encoder at 89c5fd8f),
compares its sha256 with proof and ledger, solves with `cadical --lrat`, checks with `cake_lpr` and compares the proof hash. Result: 65 of 65 `s VERIFIED UNSAT`, CNF and proof hashes equal, 1,611 s, longest 1,025 s.
It confirms the runs and that the CNFs belong to the proof. It is not a review of the encoder or of LIVEGEN.md, and the pair is closed only given (26,29) <= 93 and (28,29) <= 98.
Columns: side; type; state; CNF sha256; proof sha256; proof bytes; verdict; seconds; proof hash equal or not.
