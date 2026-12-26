Referee tests for the audit thread's largest-root method (`audit/lp-referee/MAXROOT.md`), on which (27,27) <= 91 rests. Verdict and results: `REPORT.md`.
- `ref_ties.py`: own replay of the proof of pair 4, with own type list and own LP rows.
- `ref_maxsat.py`: real graphs against the CNF encoder, also with damaged encoders. `ref_maxlp.py`: real graphs against the certificates of `maxroot.py`. `ref_tiesplant.py`: the same for `maxties.py`.
- `ref_cubes.py`: the cubes of `maxcube.py` against the finished CNF.
