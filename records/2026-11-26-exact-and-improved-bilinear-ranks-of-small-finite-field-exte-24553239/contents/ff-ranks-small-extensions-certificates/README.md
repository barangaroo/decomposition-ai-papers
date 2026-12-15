# Exact and improved bilinear ranks of small finite-field extensions

Certificates and verifiers for the paper of the same name (A. R. Pullagurla, 2026).
Zenodo record: https://doi.org/10.5281/zenodo.24553239 .
This record supersedes the bound for F_{2^8} in our earlier record
https://doi.org/10.5281/zenodo.24528655 (rank >= 21), which it references.

"Rank" is the general (asymmetric) tensor rank, or bilinear complexity, over the base field.
Every lower bound holds for every division algebra of the given dimension (associativity,
commutativity and a unit are not assumed), in particular for the field extension.

| Folder | Result | New interval for the field | Previous |
|---|---|---|---|
| `f4_5` | every 5-dim division algebra over F₄ has rank ≥ 11 | μ₄(5) = 11 | [10, 11] |
| `f5_6` | every 6-dim division algebra over F₅ has rank ≥ 13 | μ₅(6) = μ₅^sym(6) = 13 | [12, 13] |
| `f2_7` | every 7-dim division algebra over F₂ has rank ≥ 19 | μ₂(7) ∈ [19, 22] | [18, 22] |
| `f4_7` | every 7-dim division algebra over F₄ has rank ≥ 16 | μ₄(7) ∈ [16, 17] | [15, 17] |
| `f2_8` | every 8-dim division algebra over F₂ has rank ≥ 22 | μ₂(8) ∈ [22, 24] (AES field) | [20, 24]; ≥ 21 in zenodo.24528655 |

Sources of the previous intervals:
- Lower ends are the code bounds (Brockett–Dobkin). The bound 15 for F_{4^7} uses the
  nonexistence of a [14,7,7]₄ code, which follows by shortening from Greenough–Hill (1994).
- Upper bounds:
  - 11 and 17 over F₄, 22 and 24 over F₂: Cenk–Özbudak (2010), as tabulated in Ballet et al.,
    Russian Math. Surveys 76(1) (2021) 29–89, Table 2 (arXiv:1906.07456).
  - 13 over F₅: Randriambololona, J. Complexity 28 (2012), Prop. 4.3(b) (arXiv:1107.0336).
- The F₂ intervals [18,22] and [20,24] are Table 1 of Dumas–Lia–Sheekey, arXiv:2602.09577.

## Layout

- `paper/`: LaTeX source and PDF.
- `verify/<theorem>/`: the verifiers for each theorem.
  - `swarm/`: verifiers from the search that found the proof.
  - `audit/`: an independent auditor's own code, written separately, with its positive controls.
  - `quick.sh`: the QUICK checks.
  - `full.sh`: the full runs.
- `data/<theorem>/`: inputs the verifiers need: code class lists, generator matrices,
  automorphism groups, orbit and case lists, control instances. `data/f2_8/` also has the
  SHA-256 manifest of the DRAT proofs and three sample proofs.
- `logs/audit_*.md`: the independent audit reports, one or two per theorem.
- `logs/<theorem>/`: representative logs of the original runs.

The two verifiers for each theorem share no code. The swarm's own verifiers (C++ and
Python) share one design, so the independent check is the `audit/` code.

## Requirements

- A C and C++ compiler (`cc`, `c++` with `-std=c++20`).
- Python 3, standard library only, except the SAT checks.
- The SAT checks for `f2_7` (cross-check only), `f4_7` (positive control) and `f2_8` (step 4)
  need PySAT (`pip install python-sat`). We used python-sat 1.9.dev24, which bundles
  CaDiCaL 1.9.5 (`Cadical195`).
- DRAT proofs are checked with drat-trim (https://github.com/marijnheule/drat-trim; we used
  git commit 2e3b2dc, 2024-11-25).
  - Put it on PATH or set `DRAT_TRIM=/path/to/drat-trim`.
  - Without it, QUICK mode prints `SKIP`, not `FAIL`, for the DRAT checks.
- No binaries are shipped. The scripts compile everything into `verify/<theorem>/build/`.

## QUICK mode

From this folder:

    JOBS=8 sh verify/run_all.sh

This runs `verify/<theorem>/quick.sh` for all five theorems and prints one `PASS`/`FAIL`/`SKIP`
line per check. It ends with `ALL QUICK CHECKS PASSED` and exit status 0 when every check passes.
It takes about 10–15 minutes on 8 cores. Each `quick.sh` can also be run alone, e.g.
`JOBS=8 sh verify/f4_5/quick.sh`.

What QUICK mode checks:

| Theorem | QUICK checks |
|---|---|
| `f4_5` | Swarm C++ classification of [10,5,≥5]₄ codes, rerun to byte-identical class and orbit files: 4 classes, 28,318 unordered MI pair orbits, 561,272 ordered MI cosets. Swarm C++ exhaustive search on every 20th orbit (1,416 orbits, all class pairs) with self-tests and F_{4^3}/F_{4^4} positive controls. Swarm Python: classification, orbit audit, search on every 100th orbit. Auditor: 2 of the 18 classification-count parts plus the mass formula 48,637,480,320. Auditor's F₃ positive control: all 1,752 rank-10 solutions, each checked to be a division algebra. Auditor: planted-subspace test and one full search job. |
| `f5_6` | Classification of [12,6,≥6]₅ codes into 31 classes, with mass 882,213,120 normalized matrices, by both programs. Positive controls (F_{5^n}, n = 2..6) and negative controls. 100 stratified orbits (28,003 triples) by three programs. The auditor's row u = 30 (the M19 cell: 4,255,516 triples) solved completely, and row u = 27 counted. |
| `f2_7` | The complete swarm C++ proof (unique [19,7,8]₂ code, 2 classes of [18,7,7]₂, 1,440 MI cosets in 3 orbits, 0 compatible third codes), the swarm Python steps, bent-coset uniqueness, the auditor's controls (F_{2^3}, F_{2^4}) and its search on 2 of the 19 punctures. |
| `f4_7` | Classification of [15,7,≥7]₄ codes into 4 classes (mass 18,040,320) by both programs. MI-pair samples. Full 3-mode reduction and sieve (0 survivors). The auditor's sieve on all 32 triples. Step-4 MI search on pairs (1,1) and (3,3). The S₈ positive control for F_{4^4} by three methods. |
| `f2_8` | Classification of the 13 [21,8,8]₂ classes and the C20 lemmas. The AG(2,3) positive control (7,776 MI copies, 0 MI triples) by the swarm, the auditor and SAT model counting. The F16/F32/AES-24 controls. The exact search on 10 sample pairs, including the search-only pair (12,6). Byte-identical regeneration of a CNF and a DRAT proof against the manifest. drat-trim on 3 sample proofs. |

## Full runs

`sh verify/run_all.sh full` runs every `full.sh`. Each full run is listed with commands and
the original timings in its `full.sh`. The machines were shared, so the times are approximate.

| Theorem | Full run | Original time |
|---|---|---|
| `f4_5` | swarm C++ search, all 28,318 orbits | 464 s wall on 18 threads (≈ 2.3 CPU-h) |
| | swarm Python search, all orbits | 3,120 s wall on 18 workers |
| | auditor search, 60 jobs (55,715 cases) | 18,445 CPU-s |
| | auditor classification count, 18 parts | ≈ 13 CPU-min |
| `f5_6` | swarm verifiers A and B, all 3,023,300 orbit tasks | 41 min and 67 min wall on 18 threads |
| | auditor round 2, all 31 rows (532,333,983 triples) | 35,717 CPU-s (≈ 9.9 CPU-h), 8 threads |
| | auditor M19 cell, generic solver | ≈ 76 CPU-min |
| `f2_7` | everything in `full.sh`, including the auditor's 19 punctures | ≈ 45 CPU-min |
| `f4_7` | swarm C++ pipeline | ≈ 42 s wall on 4 threads |
| | swarm Python step 2 | ≈ 390 s on 4 workers |
| | auditor step 4, all 16 ordered pairs | ≈ 1 CPU-h |
| | auditor no-symmetry rerun of (M1,M1) | 2 × 20 min |
| `f2_8` | swarm C++ verifier | 211 s on 15 threads (590 s on 3) |
| | step-4 phase-1 SAT, 91 oriented pairs | 6,458 s solve + 5,735 s drat-trim |
| | branches | ≈ 9,400 s solve |
| | hcube lemmas E6/E8/E10, 277 cubes | ≈ 15,000 s solve |
| | exact search, all decided pairs | 14,614 s |

## AES step 4 and the DRAT proofs (`f2_8`)

Step 4 of the F_{2^8} proof is decided for all 78 pairs of code classes:
- 77 pairs are UNSAT (no mutually intersecting placement).
- The AG(2,3) self-pair is SAT with exactly 7,776 copies; this is the positive control.

How the 77 UNSAT pairs are certified:
- 72 have DRAT proofs from CaDiCaL 1.9.5 that drat-trim reports as `s VERIFIED`.
- The other 5 pairs, (12,6), (8,9), (9,9), (12,12) and (12,8) in the file ids of
  `data/f2_8/all_21_8_8_codes.txt`, rest only on the independent exact search
  `verify/f2_8/audit/step4/mi_search.cpp`. Many pairs are decided by both methods.

The proofs are not in this archive. The CNFs and proofs the verdict uses are:
- 78 phase-1 pairs;
- 16 branch lemmas;
- 3 cube lemmas with 277 cubes.

That is 371 proofs and 374 CNFs: 74.7 GB uncompressed, 15.9 GB gzipped. Instead the archive has:
- `data/f2_8/drat_manifest.sha256`: SHA-256 of every uncompressed CNF and proof (748 entries).
- `data/f2_8/drat_manifest_sizes.tsv`: raw and gzip sizes.
- `data/f2_8/drat_sample/`: three small CNF/proof pairs that QUICK mode checks.

CaDiCaL is deterministic, so the proofs regenerate byte for byte; QUICK mode tests this on
one pair. To regenerate and check all proofs (about 80 GB of scratch space, roughly 10
CPU-hours to solve plus the drat-trim time):

    for s in build step4_phase1 step4_phase2 step4_iso step4_cubes layout check_drat; do
      JOBS=8 DRAT_TRIM=/path/to/drat-trim WORK=/big/disk/f2_8_work sh verify/f2_8/full.sh $s
    done

`check_drat` compares every file with the manifest and requires `s VERIFIED` from drat-trim
for each of the 371 proofs.

## Use of AI

The proofs were found and the code was written with substantial help from AI assistants,
and each result was checked by a separate AI audit that wrote its own code. The author
directed the work and takes full responsibility. Correctness rests on the arguments in the
paper and on the exact checks above.

## License

The paper and data are under CC BY 4.0. The code is under the MIT License. See `LICENSE`.
