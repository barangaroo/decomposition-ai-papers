# The Klein quartic is a strict local maximum of the first Laplace eigenvalue on genus-3 Teichmüller space (computer-assisted)

Version 2, 6 December 2026. Corrects Version 1 (doi:10.5281/zenodo.24829801). Preprint, not peer reviewed. Start with `paper/klein-quartic-lambda1-local-max-v2.pdf`.

## What changed relative to Version 1

1. **Quadrature rule (the correction).** Version 1 integrated each quadrature cell by the midpoint value plus
   `c20 * int u^2 + c02 * int w^2`. That omits the mixed Lagrange-remainder term `int c11(xi) u w`, which changes sign
   and is bounded only by `sup|c11| * hs^2 * hv^2` per cell. The C certifier and the Python interval cross-check now add
   `c11 * [-hs*hv/4, +hs*hv/4]` per unit area. All conclusions of Version 1 still certify; the printed constants change
   slightly (listed in `CHANGES_V2.md`, next to the paper).
2. **Representation matrices.** Version 1 used closed-form matrices that were checked against the relations of
   `PGL_2(F_7)` only to about `1e-28`. Version 2 adds `verify/certify_reps_klein.py` and `verify/rep_stability_klein.py`
   (run first by `verify/run_klein.sh`, step 2b). They prove, in exact integer midpoint-radius arithmetic, that an exact
   orthogonal representation lies within `1e-13` of the closed-form generators (stability lemma and alignment lemma,
   paper Section 3.6), and every generator interval used by the programs is widened by `1e-13` (`7206 * 2^-56` in C).
   `certify_klein_core.c` also gained a `--dump-gens` mode used by the stability script.
3. **Independence of the second checkers.** The two scripts in `verify/cleanroom/` are unchanged apart from reworded
   headers and one message (`run_klein.sh` instead of `run_all.sh`). The second one rebuilds its quantities by
   floating-point quadrature, which does not use the per-cell rule, but the C binary it spot-checks and the Python
   cross-check of the author verifier shared the omitted term. The second checkers are therefore **not independent of the
   author code on the quadrature rule**, and they use the closed-form matrices without the widening; they are
   cross-checks, not part of the proof.
4. **Stronger cross-check, ninth mutation test (added after the Version 2 referee pass).** In the refereed ESM code the 6x6
   Python cross-check only tested that the C and Python intervals overlap; removing the mixed term from the C certifier
   did not make the run fail. In this archive `verify_klein_local_max.py` also runs the C certifier on the same 6x6 grid
   and asserts that all six endpoints agree with the Python enclosures to within 1e-3 of their width (honest run: at most
   3.3e-5; without the mixed term: about 0.2), and the mutation list has a ninth entry `mixed_term_removed` (a temporary
   copy of the C source with `err_uv` set to `[0,0]`, which the run rejects). Lines changed relative to the ESM
   `verify_klein_local_max.py`: constant `MIXED_TERM_CHECK_TOL`; signature and final block of `cross_check_c99_vs_mpmath`;
   new `build_mutant_binary_no_mixed_term`; the `bin_override` argument of `run_c99_core`; the cross-check block in
   `run_full_verification` (extra 6x6 C run, about 15 s); one new entry in `run_mutation_tests` and the strings "8" to "9".
   `run_klein.sh` only changes its echo text. The check is a consistency check between two programs written by one author,
   not an independent derivation of the rule. The tolerance is relative to the 6x6 width, so an error below 1e-3 of that width
   (about 0.5% of the mixed term) would pass, and the 36x36 grid is not compared. (Compiling the mutated C copy needs
   `-Wno-unused-variable`, which the verifier passes.)
5. **Driver script.** `verify/run_all.sh` is replaced by `verify/run_klein.sh` (same steps plus step 2b).
6. **Unchanged from Version 1:** `data/klein_certificates.json` and `tools/generate_klein_certificates.py` (byte
   identical), `LICENSE`, and the clean-room algebra script (apart from the header wording).

## What is claimed

Let `X_3` be the Klein quartic with its hyperbolic metric (area 8π) and `λ1` the first positive Laplace eigenvalue.
There is a neighbourhood `U` of `X_3` in the 12-dimensional Teichmüller space `T_3` with `λ1(X) < λ1(X_3)` for every
`X` in `U` other than `X_3` (paper, Theorem 5). Along the way: `λ1(X_3)` lies in `[2.67742387, 2.67844194]` (Theorem 2).
Its multiplicity 8 was proved by Fortier Bourque and Petri (arXiv:2111.14699v4, Theorems 1.2 and 5.1); the
archive re-proves it independently. Our bound 4.686011 for larger eigenvalues is weaker than their `lambda_9 >= 5.5`. In a real-analytic chart,
`λ1` decreases at least linearly in every direction, with slope at least 0.1144151 (Theorems 4 and 5).

Kinds of evidence: exact symbolic algebra (Theorem 1); outward-rounded interval arithmetic in Python (`mpmath.iv`)
and in an integer-only C program (Theorems 2–4); a paper argument for the final step (Kato perturbation theory,
Ahlfors chart, heat-trace bound) and for the representation-stability lemmas. Nothing is formalized in a proof assistant.
Global maximality is not claimed.

## Contents

| Path | What it is |
|---|---|
| `paper/` | the paper (Markdown source and PDF) and `CHANGES_V2.md` (every changed constant, with its source line) |
| `data/klein_certificates.json` | untrusted witness: candidate eigenvalues and polynomial coefficients (decimal strings); same file as Version 1 |
| `verify/certify_klein_core.c` | integer-only fixed-point interval certifier (C99, scale 2^56, outward rounding), corrected quadrature, widened representation matrices, `--dump-gens` |
| `verify/verify_klein_local_max.py` | main verifier: Theorems 1–5, Python interval cross-check of the C integrals (6x6 grid, also compared with the C certifier on the same grid), 9 mutation tests |
| `verify/certify_reps_klein.py`, `verify/rep_stability_klein.py` | representation-stability certificate (new in Version 2) |
| `verify/cleanroom/` | two check scripts written separately from the code above (see "Independence") |
| `verify/run_klein.sh` | runs everything |
| `tools/generate_klein_certificates.py` | produced the witness; not part of the proof, not run by `run_klein.sh` |
| `logs/` | logs of the Version 2 run from a clean copy of this archive |

## How to verify

```
bash verify/run_klein.sh            # or: PY=/path/to/python3 bash verify/run_klein.sh
# PY must be one executable; to use `python3 -I`, point PY at a wrapper script that runs it
```

Needs `clang` (C99) and Python 3 with `sympy` and `mpmath` (not in the standard library; the Version 2 replay used Python 3.9.6 with
SymPy 1.14.0 and mpmath 1.3.0, run through a wrapper script that executes `python3 -I`; Version 1 used Python 3.12.13). NumPy is optional: `rep_stability_klein.py` uses it only if present, to speed up exact integer matrix
products. Expected last line: `run_klein.sh: all steps exited 0`. Runtime on an Apple M5 Max
(single thread): about 166 to 172 s in the recorded replays, 209 s under heavy load; see the paper, Section 4, and `logs/`.

## Independence

`cleanroom/cleanroom_verify_klein_algebra_and_geometry.py` rederives the quaternion order, systole, character table,
isolation geometry and an interval heat-trace bound. `cleanroom/cleanroom_verify_klein_intervals.py` recomputes the
splitting constants with 45-digit Gauss–Legendre quadrature (floating-point, not part of the proof), spot-checks the
overlap points against the C bounds, and checks that the C binary rejects a corrupted witness. As stated above, the
second checkers are not independent of the author code on the per-cell quadrature rule of the C certifier and the
Python cross-check.

## What the code does not check

The analytic theorems used in the paper (spectral theorem, heat-kernel formulas on the hyperbolic plane, mean-value
property, Ahlfors chart, implicit function theorem, Kato's reduction) and the two representation-stability lemmas are proved or cited in the paper, not checked by
code. Correctness of compiler and hardware is assumed.

## Licence

See `LICENSE` (text CC BY 4.0, code and data MIT). Text and code were produced with substantial help from AI systems;
the author directed the work.
