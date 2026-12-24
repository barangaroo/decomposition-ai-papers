# (31,32) at 113 edges: ex(31,32) <= 112, as an implication

186219 pairs of degree sequences. 186218 have an exact LP certificate (`pairfar_31_32_113.jsonl.gz`). The last pair, rows 3x11 4x20 and columns 3x15 4x17, was closed by thread c4star (claude/exact-c4star fdf80a3,
`c4star/g8_31_32/`, copies here as `c4star_*`): 96 steps, 37 CNFs with live types, all `s VERIFIED UNSAT`, 59 LP steps; at the end no type is left for a column of degree 3. Same pair and same bounds as here (compared).

**Checks.** Exact audit here: 186218 certificates checked, 0 bad, 1 pair missing, namely that one: AUDIT PASS with 1 named gap (`audit_log.txt`). c4star's replay of the last pair: PASS with g10-c's `livegen.py`, and with the audit's `liveown.py` for the LP steps.
Not done: an outside check of the LP certificates; the replay of the last pair was not repeated here.
**Inputs:** at most the 77 bounds of `assumes_31_32.csv` (not minimised). Open among them: see `../REFUTATIONS.md`.
