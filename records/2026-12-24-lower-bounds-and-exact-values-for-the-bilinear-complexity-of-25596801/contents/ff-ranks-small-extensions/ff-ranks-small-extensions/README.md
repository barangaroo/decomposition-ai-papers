# Lower bounds and exact values for the bilinear complexity of multiplication in small extensions of finite fields (version 2)

Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637. 24 December 2026.
Zenodo DOI 10.5281/zenodo.25596801; version 1: doi:10.5281/zenodo.24553239. Preprint, not peer reviewed.

This archive holds the paper (`paper/`, PDF and LaTeX source), the data and programs for every
computer-assisted step, the logs, and a dated prior-work search log (`SEARCH_LOG_2026-12-24.md`).

## What version 2 adds

- Part (3) of Theorem 1.1 and Corollary 1.2 (first deposited in doi:10.5281/zenodo.24561056) and part (4)
  (first deposited in doi:10.5281/zenodo.24528655), consolidated with the five parts of version 1.
- Proposition 4.2: an explicit symmetric bilinear algorithm of length 13 for multiplication in
  F_{5^6} = F_5[t]/(t^6+t^5+t^4+1) (`data/f5_6_upper/rank13_f5_6.json`). The bound itself follows from
  Randriambololona (2012), Prop. 4.3(b).
- Corollary 1.3: the product of two binary polynomials with 8 coefficients has bilinear complexity at
  least 22 (previous lower bound 21, Wang, arXiv:2603.07280v11). It follows from part (7) because
  multiplication in F_{2^8} is that product followed by reduction modulo an irreducible octic.
- Credit for independent work found after version 1: in a Kaggle discussion thread of 6 November 2026
  (discussion 756476), the user xolotlmictlan posted proofs of mu_4(5) = 11 and of the symmetric value
  14 for F_{4^6}, and the user pjmathematician announced the asymmetric value mu_4(6) = 14 with a proof
  sketch; the GitHub repository `Dyst-0/mu4-lean-proofs` (created 7 November 2026) gives a Lean 4 proof
  of mu_4(5) = 11 and mu_4(6) = 14. Part (1) gives the same field value of mu_4(5); its new content is
  the bound for every 5-dimensional division algebra over F_4. For F_{4^6} the announced value 14 is
  larger than the bound 13 of part (4). Later, a Zenodo preprint by Scientist42
  (doi:10.5281/zenodo.24774918, 3 December 2026) independently stated the field case of part (3) and
  the convolution bound of Corollary 1.2. See Section 1.2 of the paper.
- `verify/additions/`: a third, separately written check of Proposition 4.2 and of the two facts the
  proof of Corollary 1.3 uses, with a stress test (independent recomputation, 15,624 alternative
  defining polynomials, every single-entry change of the 13 terms, deletions, tampered terms).
- Every Python verifier now refuses to run under `python -O` (a two-line guard at the top; no other
  change to the programs of version 1 and of the earlier records).
- `logs/quick_v2/`: logs of a quick-mode replay of this archive on 24 December 2026; 135 checks passed, 0 failed, 1 skipped (drat-trim not installed) (`run_all.sh`);
  `quick_f3_6.log` is a rerun of that part after its script was made to assert the counts it prints.
  `logs/additions_check.log`, `logs/additions_stress.log`: the version-2 checks from a fresh unzip.

## Version-2 checks

    cd verify/additions && python3 check_additions.py   # well under a second
    cd verify/additions && python3 stress.py            # a few seconds

Both use only the Python standard library and exact integer arithmetic, and end with
`ALL ADDITION CHECKS PASSED` and `STRESS PASSED` only if every assertion holds.

## Programs and data (all parts)

The programs below accompany the paper "Lower bounds and exact values for the bilinear complexity
of multiplication in small extensions of finite fields". They cover every computer-assisted step of the proofs. All arithmetic is exact (integers,
finite fields, bit sets). No binaries are shipped; the scripts compile everything.

"Rank" is the bilinear complexity (tensor rank) over the base field. Every lower bound holds for
every division algebra of the given dimension (associativity, commutativity and a unit are not
assumed).

| Folder (`verify/`, `data/`) | Statement in the paper | Programs |
|---|---|---|
| `f4_5` | every 5-dimensional division algebra over F4 has rank >= 11 | search (C++, Python), independent audit (C) |
| `f5_6` | every 6-dimensional division algebra over F5 has rank >= 13 | search (C++), independent audit (C) |
| `f5_6_upper` | an explicit symmetric algorithm of length 13 for F_{5^6} over F5 | builder and independent checker (Python) |
| `f3_6` | every 6-dimensional division algebra over F3 has rank >= 14 | three programs (C++, C++, Python), no shared code |
| `f4_6` | every 6-dimensional division algebra over F4 has rank >= 13 | search (C++), independent check (Python) |
| `f2_7` | every 7-dimensional division algebra over F2 has rank >= 19 | search (C++, Python), independent audit (C, Python) |
| `f4_7` | every 7-dimensional division algebra over F4 has rank >= 16 | search (C++, Python), independent audit (C, Python) |
| `f2_8` | every 8-dimensional division algebra over F2 has rank >= 22 | search (C++, Python), independent audit (C++, SAT encodings with DRAT proofs) |
| `additions` | version-2 checks of Proposition 4.2 and of the two facts used for Corollary 1.3 | separate checker and stress test (Python) |

In each `verify/<part>/`, `search/` holds the programs written with the search that found the
proof, and `audit/` holds programs written independently, sharing no code with `search/`.

## Requirements

- A C and C++ compiler (`cc`, and `c++` with `-std=c++20`).
- Python 3 (standard library) for most checks.
- PySAT (`pip install python-sat`; we used 1.9.dev24 with CaDiCaL 1.9.5) for the SAT checks in
  `f2_7` (cross-check), `f4_7` (positive control) and `f2_8`. Without it these checks print `SKIP`.
- drat-trim (https://github.com/marijnheule/drat-trim) for the sample DRAT proofs in `f2_8`.
  Put it on `PATH` or set `DRAT_TRIM`; without it those checks print `SKIP`.

## How to run

From the top folder of this archive (the folder that holds `verify/` and `data/`), run:

    JOBS=8 sh verify/run_all.sh

This runs `verify/<part>/quick.sh` for all eight parts. Each check prints one line starting with
`PASS`, `FAIL` or `SKIP`. Every program asserts its own counts and exits with a non-zero status
on failure; the scripts also check the expected counts in the output. The run ends with
`ALL QUICK CHECKS PASSED` and exit status 0 only if no check failed. A single part can be run
alone, e.g. `JOBS=8 sh verify/f3_6/quick.sh`.

Measured times (2026-12-05, Apple silicon, 18 cores shared with other jobs, the eight parts run
at the same time with `JOBS=3`): `f5_6_upper` 1 s, `f2_7` 8 min, `f4_6` 10 min, `f4_7` 18 min,
`f2_8` 18 min, `f3_6` 23 min, `f4_5` 23 min, `f5_6` 28 min; about 2.1 CPU-hours in total and
28 minutes of wall time. `run_all.sh` runs the parts one after another; to run them in
parallel, start each `verify/<part>/quick.sh` separately. A replay of this archive on 24 December 2026
(`run_all.sh`, JOBS=4, parts one after another) took f4_5 371 s, f5_6 530 s, f3_6 553 s, f4_6 192 s,
f2_7 115 s, f4_7 208 s, f2_8 367 s and f5_6_upper under 1 s. The independent Python check in
`f4_6` can be skipped with `F4_6_SKIP_PY=1`.

What the quick mode covers:

- `f4_5`: classification of the [10,5,>=5]_4 codes (4 classes, regenerated byte for byte), the
  28,318 cases, the exhaustive search on a 1-in-20 sample of the cases and the independent
  search on further cases, positive controls over F3 and F4.
- `f5_6`: classification of the [12,6,>=6]_5 codes (31 classes, mass formula), positive and
  negative controls, 100 stratified cases by three programs, one complete row of cases.
- `f5_6_upper`: the explicit algorithm of length 13 is checked on all 36 basis products, rebuilt
  from the elliptic-curve construction, and a tampered copy is rejected.
- `f3_6`: the complete proof, run by three programs: no three pairwise mutually intersecting
  ternary Golay codes, the 10 classes of [13,6,>=6]_3 codes, the 235 double cosets and the
  exhaustive exclusion of all scalings (0 survivors).
- `f4_6`: the complete proof, run by two programs (0 surviving scalings).
- `f2_7`: the complete C++ proof, Python steps, the independent audit on 2 of the 19 punctures,
  controls over F_{2^3} and F_{2^4}.
- `f4_7`: classification of the [15,7,>=7]_4 codes (4 classes), the full 3-mode reduction and the
  decisive sieve on all 32 triples (0 survivors), samples of the S_15 searches, controls.
- `f2_8`: classification of the 13 [21,8,8]_2 code classes and the lemmas for the class with a
  zero coordinate, the AG(2,3) positive control (7,776 copies), exact search on sample class
  pairs, regeneration of a CNF and a DRAT proof against the manifest, drat-trim on 3 samples.

## Full runs

`sh verify/run_all.sh full` runs every `verify/<part>/full.sh`. The full runs take many
CPU-hours; each `full.sh` lists its commands and the original timings. For `f3_6`, `f4_6` and
`f5_6_upper` the quick mode is already complete.

For `f2_8`, 72 of the 77 excluded pairs of code classes were also certified by DRAT proofs
checked with drat-trim. The full set of CNF files and proofs is about 76 GB uncompressed
and is not included. `data/f2_8/drat_manifest.sha256` lists the SHA-256 hash of every file;
the proofs are regenerated byte for byte by CaDiCaL 1.9.5 with
`sh verify/f2_8/full.sh <stage>` (see that file), and `verify/f2_8/make_cube_cnf.sh`
rebuilds the CNF of any cube. The remaining 5 pairs rest on two independent exact searches.

## Licence

Code: MIT License. Data: CC BY 4.0. See `LICENSE`.
