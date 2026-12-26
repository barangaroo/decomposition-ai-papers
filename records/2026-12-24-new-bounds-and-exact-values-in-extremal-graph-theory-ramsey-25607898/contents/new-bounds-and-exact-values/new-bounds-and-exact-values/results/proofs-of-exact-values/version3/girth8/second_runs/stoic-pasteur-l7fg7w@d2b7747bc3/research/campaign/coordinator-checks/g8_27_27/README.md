# Second run of (27,27) at 92 edges, girth 8

All 33 SAT steps of the audit's proof (claude/exact-audit fa92c4a, `audit/lp-referee`, pairs 0, 1 and 4; pairs 2 and 3 are transposes) run again on the coordinator's machine, 23 Dec 2026, 15:50 to 16:16 UTC.

- 33 of 33: CNF hash equal, proof hash equal, `s VERIFIED UNSAT` by cake_lpr.
- `maxcheck.py` on pairs 0 and 1: PASS. `maxties.py ... check` on pair 4, with this ledger: 106 steps, no type left, PASS.
- Files: the three ledgers (type; CNF sha256; proof sha256; proof bytes; verdict; seconds) and the console log.

This is a repeat with the audit's own programs. It shows that the steps are reproducible, not that the argument or the encoder is right; those are read separately by g8-d.

An earlier second run (pairs 0 and 1 in full, 17 types of pair 4) had also agreed, but its ledgers were overwritten by mistake before they were saved. This run replaces it.
