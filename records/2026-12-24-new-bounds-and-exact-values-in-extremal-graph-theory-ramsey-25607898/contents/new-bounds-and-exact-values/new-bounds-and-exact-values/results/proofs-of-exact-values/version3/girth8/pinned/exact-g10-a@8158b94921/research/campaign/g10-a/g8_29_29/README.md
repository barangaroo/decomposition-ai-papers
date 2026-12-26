# (29,29) at 101 edges, girth 8: degree pairs 4, 6 and 7 (with g10-c, who has 0, 1, 2, 3, 5)

**Pair 4 (and its transpose 6) CLOSED on 2026-12-23**, as an implication from the bounds below. `live_29_29_101_4.json`: 450 steps, 385 exact LP steps and 65 CNFs, all `s VERIFIED UNSAT` (solver time 35 min for the 66 rows of the ledger). `livegen.py check` PASS twice: with `livegen_s.py` and with g10-c's file at 816f054 (`check_pair4.log`). No second run of the CNFs yet.
How: after 2 hard degree-5 types, a sweep over ALL live types with 40 s each, largest w first, LP after every 3 (c4star's idea). About 60 small refutations started a chain of LP steps that removed the last degree-5 types. The sub-cases of `sub5/` were not needed in the end; that folder is an unused, refereed method.
**Pair 7 CLOSED on 2026-12-23** under the same two assumed bounds: `subv/pair7/`.
Inputs `minimal_29_29.csv` (g10-c's `assumes_29_29.csv`), which **assumes** (26,29) <= 93 and (28,29) <= 98: a finished pair is an implication.

Programs: g10-c's `livegen.py` (LIVEGEN.md, e887938e; not refereed) on the audit's `lp-referee` (89c5fd8f). `livegen_s.py` is the same file with `assert not SYM` replaced by `SYM=False`, so that pairs with R = C can be run (no double drops).
`run29.py` = step R for named types, same ledger and proof files; `livegen_s.py .. check` replays them. `plan29.py`, `sub29.py`, `lst.py` only plan.

Plans: pair 4 closes when one column type is refuted (`3:4.4 3:4.4 5:3.3.3.3`), or all 5 live types of the one row of degree 5. Pair 7: at least 8 types (`m7_1.0.log`), or 10 with w >= 24 (`m7_1.5.log`).
