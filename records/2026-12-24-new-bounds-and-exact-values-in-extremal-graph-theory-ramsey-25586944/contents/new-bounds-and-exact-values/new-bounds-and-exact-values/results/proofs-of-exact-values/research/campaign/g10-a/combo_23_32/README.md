# (23,32) <= 75 by combining exact counts with the configuration LP

**Status (2026-12-23 12:15 UTC): ex(23,32) <= 75 is proved given its inputs** (smaller cells, listed in `PROOF.md`). With the 75-edge witness graph in the ledger, ex(23,32) = 75 on the same condition, and ex(23,33) <= 77 follows by
one deletion. The argument is refereed (`../REFEREE3.md`: PASS, conditional). All 119 cubes are `s VERIFIED UNSAT`; they finished after the referee's report, so their results have been checked by this thread's `check119.py` and `check.py` only (`check_output.txt`).
Of the 840 root refutations, 52 have been solved twice.

- `PROOF.md`: the proof, its inputs, and the shorter route without the coarse cubes.
- `certs.json`, `typecerts.json`: 15 + 15 integer certificates. `roots_840.json`: the refuted configurations.
- `check.py G10THEORY_DIR`: checks all certificates and the case lists with integers. `check119.py WORK`: ledger completeness and the CNF hashes of the 119 cubes.
- `list119.csv`, `run119.py`: the cubes. `runs119_a.csv` (this thread) and `runs119_b.csv` (thread g8-d, commit 2a9f880): the results; cubes done by both have identical CNF hashes.
- `sub119.py`, `sub.csv`: cubes 9 and 12 once more, split into 24 and 34 subcubes with a verified cover (cube 6 was started this way too, but its unsplit run finished first).
- `make_certs.py`, `make_typecerts.py`, `combo.py`: how the certificates were found. Not part of the proof.
