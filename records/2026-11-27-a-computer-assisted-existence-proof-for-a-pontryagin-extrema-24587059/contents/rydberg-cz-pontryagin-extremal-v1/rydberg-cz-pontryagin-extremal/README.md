# A Pontryagin extremal of the global Rydberg-blockade CZ gate

Paper, certificate and verifiers for *A computer-assisted existence proof for a Pontryagin
extremal of the global Rydberg-blockade CZ gate, with Ω₀T\* ∈ [7.611389105, 7.611389110]*
(A. R. Pullagurla, 2026).

## Results

Model: two atoms, one global laser pulse with |Ω(t)| ≤ Ω₀, perfect Rydberg blockade
(Jandura–Pupillo, Quantum 6, 712 (2022)). Times are in units of 1/Ω₀.

- **Theorem 1 (computer-assisted).** The time-symmetric shooting equations of the Pontryagin
  maximum principle have exactly one solution in an explicit box of radius 2⁻¹⁵. It is an exact
  CZ gate up to single-qubit z-rotations, a normal Pontryagin extremal, and has
  7.611389105 ≤ Ω₀T\* ≤ 7.611389110.
- **Theorem 2 (hand proof).** The minimum-time problem has no abnormal extremals, for any
  duration.
- **Theorem 3 (computer-assisted).** In the family of two equal constant-detuning segments
  with one phase jump (Levine et al.), every exact gate has Ω₀T > 8.5, and an exact gate
  exists with Ω₀T ∈ [8.58536, 8.58537]. The interval (8.5, 8.58536) is not excluded.

**Not claimed.** The extremal of Theorem 1 is not shown to be a local or global minimum of
the gate time; no second-order conditions are checked and global time-optimality is open.
The result is consistent with the published T\* = 7.612 of Jandura and Pupillo; it lies
9.4·10⁻⁵ (relative 1.2·10⁻⁵) below the duration in their Table 1, within their stated
tolerance. Nothing here indicates an error in their work.

**What rests on hand proofs.** The reduction of the gate and extremal conditions to the
shooting map, the second-derivative bounds used for the interval Jacobian (Lemma 5.2), the
sign estimate (Lemma 5.3), and Lemmas 7.1 and 7.2 are proved in the paper and are *not*
machine-checked. Both verifiers implement the same formulas from these lemmas.

## Files

| Path | Contents |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | The paper |
| `data/cz_certificates.json` | Certificate: exact rationals only (integers and `"p/q"` strings) |
| `verify/verify_cz_py.py` | Verifier V1: Python 3 standard library, `fractions.Fraction` |
| `verify/verify_cz_cpp.cpp` | Verifier V2: C++20, own big-integer and rational classes |
| `verify/run_verify.sh` | Compiles V2 and runs both verifiers |
| `tools/generate_certificates.py` | Floating-point search that wrote the certificate (not trusted by the verifiers) |
| `logs/verify.log` | Output of a run of `verify/run_verify.sh` |
| `LICENSE` | MIT (code). The paper is CC BY 4.0 |

## Running the checks

Requirements: bash, Python 3 (standard library only), a C++20 compiler.

```bash
bash verify/run_verify.sh
```

This takes about one minute. Set `CXX` or `PYTHON` to choose a compiler or interpreter.
Expected last lines: `BOTH VERIFIERS PASSED.`

To regenerate the certificate (optional, not needed for verification; it uses machine
floating point, so other platforms may produce a different but equally checkable file):

```bash
python3 tools/generate_certificates.py
```

## Reading the verifier output

The verifiers print eight "gates", named by the project that produced the certificate. How
they relate to the paper:

| Gate | Used for |
|---|---|
| 0 | input hygiene (no decimal literals) |
| 1 | polynomial identities and the parity fact; the paper proves what it needs by hand |
| 2 | enclosures of π, √2, √3; Jandura–Pupillo Table 1 costate returns both Rydberg populations below 10⁻⁸. The "universal bound 2.4189" arithmetic is **not used** (no derivation); the paper uses its own Lemma 7.2 |
| 3 | **not claimed in the paper.** Interval inequalities meant for a lobe-count bound M ≤ 251; the analytic lemma behind them is not proved |
| 4 | Theorem 3 (box cover, tail arithmetic, root enclosure) |
| 5 | Theorem 1 (Krawczyk test on radii 10⁻⁹ and 2⁻¹⁵) |
| 6 | local exclusion near the same solution; not used in the theorems |
| 7 | ten corrupted inputs are rejected |

A `[PASS]` line means that the stated computations succeeded. It does not mean that the
headline in the gate's label is a theorem; in particular the words "Global" and
"M <= 251" in the labels are not claims of this package.

## Differences from the source campaign files

- `verify/verify_cz_cpp.cpp`: unchanged (byte-identical).
- `verify/verify_cz_py.py`: the header docstring was rewritten (it quoted an older radius and
  enclosure), and the certificate path is now the first command-line argument, defaulting to
  `../data/cz_certificates.json`. No check was changed.
- `data/cz_certificates.json`: the descriptive `"title"` string was changed (the old one
  said "Global Time-Optimality", which is not proved). No number was changed; neither
  verifier reads this field.
- `tools/generate_certificates.py`: the same title string, the header docstring and the
  output directory (`../data`).
- `verify/run_verify.sh`: rewritten to be portable (no fixed interpreter path, compiler
  autodetected, binary built in a temporary directory).

Both verifiers were rerun after these edits (`logs/verify.log`), and the generator reproduces
the packaged certificate byte for byte on the machine used.
