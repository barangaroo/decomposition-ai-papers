# A partial independent replay of arXiv:2611.34855v1 (real equiangular lines in dimensions 18–20), version 2

The theorems `N(18) = 57`, `N(19) = 72`, `N(20) = 90` and their proofs are by V. Djaljapayan, Z.-Q. Liao and W.-H. Yu (arXiv:2611.34855v1, in collaboration with OpenAI's GPT-6). This package adds no bound. It re-implements part of the paper's finite computations from the manuscript text in exact arithmetic and records what was and was not covered.

Version 2 adds two things to version 1 (DOI 10.5281/zenodo.24629763):

- dimension 19: the marked Niemeier sections of Sections 3.6.2–3.6.3 (`independent/d19/sec36.py`, `sec36_run.py`, with two second implementations: `sec36_verify.py` and `sec363_referee.py`). With them, every computation that the paper's proof of `N(19) <= 72` delegates to a program is recomputed from the text (one Stage A row was taken from the authors' verifier) and reaches the conclusion the proof needs. Of the twenty bounds of Table 10, 15 equal the paper's and 5 do not; the orbit rows of Table 9 for `A2^12` (88, 81, 7) are reproduced under a group of order 1,320 that the text does not name (`replay_note.md`, Section 3, items 5 and 6);
- dimension 18: a partial replay of Theorem 2.4 (`independent/d18/thm24_*.py`, `independent/d18/certs_thm24/`). Of the 5,366 root types of that theorem, 2,735 are excluded by recomputation (19 of rank at most 5, 1,131 of rank 17, 1,585 of rank 18) and 11 more given the paper's reduction to codes; 7 terminal types, 4 further types of rank 17 and the 2,609 types of ranks 6–16 are not.

Contents:

- `replay_note.md`: the note (the PDF in the record is the same text). Start here: Section 2 lists every part of the paper with its status, Section 6 says what this does not show.
- `REFEREE_NOTE.md`: the referee report on the first version of this replay, and an addendum on the audit of the version 2 additions.
- `independent/shared/LEMMAS.md`: hand check of Lemmas 1.2, 1.3, 2.2.
- `independent/d20/`, `independent/d19/`, `independent/d18/`: the scripts, each with a `RESULT.md` and a `run_all.py`.
- `independent/d19/certs/`: 20,561 exact Farkas certificates (6,705 root types, Theorem 3.1) checked by `stageA_verify.py`, standard library only.
- `independent/d18/certs_thm24/`: exact cuts for the root types of rank 17 (32,900 cuts) and rank 18 (2,408 cuts) of Theorem 2.4, checked by `thm24_sieve_verify.py`, standard library only.
- `independent/d18/results/`, `independent/d19/results36/`: output of the last run (rewritten by every run; no runner reads a verdict from them).
- `logs/`: our own run logs. Local paths were replaced by `<package>`, `<upstream>`, `<lab>`, `<scratch>`, `<home>`.

## Run

Python 3.12; `numpy`, `networkx`, `sympy` for dimension 18 and for steps 6–8 of dimension 19, `numpy` for dimension 20, nothing beyond the standard library for the certificate verifiers. From this folder:

    python3 independent/d20/run_all.py
    python3 independent/d19/run_all.py
    python3 independent/d18/run_all.py

Runtimes on an Apple M5 Max are in `replay_note.md`, Section 5, and in `logs/`. Do not use `python -O`: the scripts refuse or rely on assertions.

The authors' repository <https://github.com/Wideep886/Equiangular_Lines_Maxima> has no open licence, so none of its files are included. The first two steps of the dimension-19 runner (72-line witness, coverage) read `dimension-19/reproduction/EL19_Certificates.zip` from a checkout at commit `9277bb1`; put the checkout at `./upstream` or set `X30_UPSTREAM_DIR`. The SHA-256 of that file is checked. Without the checkout those two steps are reported NOT RUN and the runner exits with status 2. Dimensions 18 and 20 need nothing from the authors.

## What this does not show

It is not an independent proof of `N(18) <= 57`: of the 5,366 root types of Theorem 2.4 only 2,735 are excluded by our recomputation (and 11 more conditionally); the 2,609 root types of ranks 6–16 rest on the authors' own replay, because the manuscript names the tests used there without defining them. It is not a verification of `N(19) <= 72` either: the computations that the proof delegates to a program are recomputed, but the proof also needs prose that was only read (Section 3.6.1, the written argument that excludes 1,584 marking records of `A2^12`, the lemmas) and the published bounds of 48 and 59 lines in dimensions 17 and 18. So for dimension 19 this corroborates the computations and no more. For dimension 20 the finite computations are recomputed, but the prose arguments were read by AI agents and are not machine-checked. No human specialist has read this package. See Section 6 of the note.

Licence: MIT for the code (`LICENSE`); the record as a whole is CC BY 4.0.

## Changes made before release of version 2 (2026-12-06)

After a further independent review: `independent/d18/thm24_sieve_verify.py` now rejects any certificate label or candidate entry that is not a JSON integer (previously such entries went through `int()`, which truncates floats; this was sound because each label is matched against a recomputed one, but it did not match the file's own description). A certificate with float label entries is now rejected with exit code 1 (`logs/d18_tamper_float_labels.log`; the tampered file is not included). The NOTE lines of `independent/d19/sec36_run.py` for the five Table 10 bounds that are not reproduced now say "cause unknown"; the header of `independent/d19/run_all.py` now describes the eight steps. `logs/d18_run.log`, `logs/d19_run.log` and `logs/d20_run.log` are from a run of this archive after these changes; `logs/d19_sec36_all_records.log` is from the earlier run and still carries the old NOTE wording.
