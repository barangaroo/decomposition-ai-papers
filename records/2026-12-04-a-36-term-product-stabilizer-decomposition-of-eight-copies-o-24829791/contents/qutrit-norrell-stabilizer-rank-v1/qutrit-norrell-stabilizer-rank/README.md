# A 36-term product stabilizer decomposition of eight copies of the qutrit Norrell state, and gamma_N <= (1 + log_3 2)/4

Preprint, not peer reviewed. DOI: 10.5281/zenodo.24829791. Paper: `paper/qutrit-norrell-stabilizer-rank.pdf` (source `.md` alongside).

**Theorem 1 (proved by hand, checked by computer).** For the qutrit Norrell state
|N> = (-|0> + 2|1> - |2>)/sqrt(6), |N>^(x8) is a linear combination of 36 tensor products of single-qutrit
stabilizer states, and |N>^(x10) of 92. Hence the stabilizer-rank exponent satisfies
gamma_N <= log_3(36)/8 = (1 + log_3 2)/4 = 0.40773244..., below the bound log_3(10)/5 = 0.41918065...
recorded in the Unitary Foundation `stabrank` repository and log_3(4)/3 = 0.42061984... of Labib and Russo
(arXiv:2605.28586v1).

**Secondary, not new.** An exact finite-field computation shows chi(|T_3>^(x3)) >= 5 for the qutrit T-state.
The `stabrank` repository already records chi(|T_3>^(x3)) >= 7 (verified tier) and = 8 (attested tier); the
computation is included only as an independent check by a different program.

## Contents

| Path | What it is |
|---|---|
| `paper/` | Paper (Markdown source and PDF) |
| `data/norrell_witnesses_exact.json` | Exact term lists for |N>^(xm), m = 4, 5, 8, 10 (coefficients in Q(omega)) |
| `verify/verify_norrell_exact.py` | Upper bounds: exact Q(omega) check of all decompositions (Python standard library only) |
| `verify/verify_lower_bounds_exact.cpp` | Lower bounds modulo a prime (C++20, standard library and threads only) |
| `verify/cleanroom/v2_cleanroom_upper.py` | Separately written (no shared code) check of the archived JSON (standard library only) |
| `verify/cleanroom/v2_cleanroom_lower.cpp` | Separately written (no shared code; same symmetry reduction) lower-bound program (C++20) |
| `logs/` | Logs of all runs from a fresh unzip of this archive |

## How to verify

Requires Python 3 (tested 3.9.6) and a C++20 compiler with `__uint128_t` (tested Apple clang 21.0.0).
The C++ programs use 16 threads.

```sh
python3 verify/verify_norrell_exact.py            # writes verify/norrell_witnesses_exact.json
cmp verify/norrell_witnesses_exact.json data/norrell_witnesses_exact.json
python3 verify/cleanroom/v2_cleanroom_upper.py    # reads data/norrell_witnesses_exact.json
clang++ -std=c++20 -O3 -march=native -pthread verify/verify_lower_bounds_exact.cpp -o lb
./lb 1000000009; ./lb 1000000297; ./lb 2000000089
clang++ -std=c++20 -O3 -march=native -pthread verify/cleanroom/v2_cleanroom_lower.cpp -o lbc
./lbc 1000000513; ./lbc 2000000089
```

Expected output:
- `verify_norrell_exact.py`: lines `m=8: chi_prod(|N>^8) <= 36` (6,561 entries) and `m=10: chi_prod(|N>^10) <= 92`
  (59,049 entries), four `REJECTED as expected` mutation lines, final line `ALL EXACT ZERO-FLOAT UPPER-BOUND & MUTATION CHECKS SUCCEEDED`.
- `cmp` prints nothing (the regenerated certificate equals the archived one).
- `v2_cleanroom_upper.py`: all four decompositions checked from the archived JSON, six rejected mutations.
- `lb <p>`: rank <= 3 gives 0 hits for |S>^3, |N>^3, |H_3>^3, |T_3>^3; positive controls are hit; rank <= 4 for
  |T_3>^3 gives `0 hits across 1454204 reduced pairs`; final line `ALL EXACT ZERO-FLOAT LOWER-BOUND PROOFS COMPLETED`.
- `lbc <p>`: the same counts (|G| = 324, 173 orbits, 1454204 reduced pairs), 0 hits for |T_3>^3 at rank <= 4.

Every success line is printed after assertions on recomputed values; the C++ programs exit non-zero on any
failed check or unexpected hit. The clean-room upper-bound script also contains a floating-point check that the
four magic states lie in distinct Clifford orbits; that part is a sanity check only.

Runtimes from a fresh unzip on an Apple M5 Max (see `logs/fresh_unzip_run.log`):
| Program | Wall time |
|---|---|
| `verify_norrell_exact.py` | 40.0 s |
| `v2_cleanroom_upper.py` | 72.4 s |
| `lb` at p = 1000000009 / 1000000297 / 2000000089 | 58.4 s / 43.9 s / 42.5 s |
| `lbc` at p = 1000000513 / 2000000089 | 68.4 s / 74.1 s |

Apple M5 Max, Python 3.9.6, Apple clang 21.0.0; boundary check `./lb 2147483648` exits with status 2.

## What is not checked by code

Submultiplicativity and the step from chi_prod(|N>^(x8)) <= 36 to gamma_N; Lemma 2 (reduction modulo p via
Hadamard's inequality); the completeness count of stabilizer states; the argument that the symmetry group may
be applied before reduction modulo p. These are proved in the paper.

## Changes relative to the working copies

`v2_cleanroom_upper.py` was changed only to read `data/norrell_witnesses_exact.json` relative to its own
location. Header comments of the two clean-room files were shortened; for the C++ file, `clang++ -O3 -S`
gives identical assembly before and after.

Text and code were produced with substantial help from AI systems; the author directed the work.

Note: the Python checks rely on `assert`; do not run them with `python -O`, which disables assertions.
