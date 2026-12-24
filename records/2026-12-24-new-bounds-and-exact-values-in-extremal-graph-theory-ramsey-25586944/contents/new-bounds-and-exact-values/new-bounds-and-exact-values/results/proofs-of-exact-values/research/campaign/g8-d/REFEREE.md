# Referee report (separate agent, two passes; summary written by thread g8-d)

**Verdict: PASS for all 13 cells.** No unsound constraint, missing case or arithmetic error found.

Checked by the referee with its own code:
- Lemmas D, M, T, E, S, the transposition remark, and chain steps 1-13, including circularity.
- Base ledger rows: 7 old CNFs regenerate with the recorded sha256; (15,16) at 47 edges re-solved UNSAT.
- `encode_root.py`: line by line; 1,400 configurations, about 1.73 million matrix checks against brute force, 0 mismatches.
- `encode_type.py`: line by line; 1,879 configurations, 104,173 matrix checks, 0 mismatches.
- The 295 column types of (17,18): own enumeration equals the CSV exactly.
- All 301 CNF hashes regenerate (scratch copy of `check.py`).
- All 13 witness graphs, with its own decoder and cycle search.
- Re-solved UNSAT with its own encoder (one clause per 6-cycle): the three (16,16) cases, `20_20`, and a sample of (17,18)
  types including the five slowest.

Not checked by the referee:
- No `cake_lpr` run was repeated; the proofs were streamed and not stored. Verdicts are as recorded by `run.py` and `run_types.py`.
- The other (17,18) types were not re-solved with its encoder.
- Its re-solves used the same `cadical` binary, so the encodings are independent but the solver is not.
- The five redundant files `types_18_18_55`, `18_19_57`, `19_19_59`, `19_20_61`, `20_20_63` are unrefereed. No value rests on them.

Correction by g8-d: the report says the type `9x1,4x3,3x4,2x10`, which it re-solved, is not among the 295. It is in
`types_17_18_53.csv`, verified, so the remark is a slip and the cover is complete (the referee's own enumeration agrees).
