# z(m,n;2,2) sweep (work in progress, NOT YET REFEREED, prior-art search still running)
Generic counting + SAT tool for exact Zarankiewicz numbers. Proof of soundness: `METHOD.md`. No published bound is used as an input.

- `settled.csv`: 39 certified exact cells with n<=40 that the first survey left open. **Do not quote 39.** 12 are NOT-NEW (published results on
  pairwise balanced designs with block sizes 3, 4 decide them), 2 were already counted by thread `zar`, so at most **25** are new, and 8 of those are
  one-step deletions from another cell in the list. "NO-SOURCE-FOUND" is not a proof of novelty.
- `base.csv`: the published bounds we compare with (survey + design facts, closed under one-line deletion); built by `baseline.py`.
- `ledger_40.json`: the certified upper bounds for all 2<=m<=n<=40 (the 19 cells with large m named by `check.py` still have only their start value).
- `python3 check.py 40` rebuilds the ledger from `certs/` (exact integers) and checks that every SAT leaf is in `satproofs.csv`.
- `python3 check_witnesses.py` checks the matrices in `witnesses.txt`.
- `test_known.py`: the filter accepts 1639 known graphs in both orientations (needs the session's scratch witness file).
- `sweep*.py`, `deep.py`, `certify.py`, `satproofs.py`, `mklb.py`, `sub.cpp`, `ls.cpp`: search and generation; they need not be trusted.
