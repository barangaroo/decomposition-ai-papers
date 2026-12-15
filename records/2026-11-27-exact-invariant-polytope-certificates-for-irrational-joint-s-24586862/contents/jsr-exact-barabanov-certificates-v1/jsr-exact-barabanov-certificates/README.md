# Exact invariant-polytope certificates for irrational joint spectral radii, with a Lean 4 soundness theorem

Verification files for the note of the same name (A. R. Pullagurla, 2026).

## What is here

Exact-arithmetic (no floating point) invariant-polytope certificates showing that the joint spectral radius (JSR) of 14 pairs of matrices equals an irrational algebraic number λ. Eleven pairs are rational; three (Daubechies 4-tap, 6-tap, and a 3×3 pair over Q(√3)) have entries in a real number field. Twelve certificates use a real polytope; two use a conjugate-symmetric complex variant.

The method is the classical invariant-polytope method of Guglielmi and Protasov (arXiv:1106.3755). For seven of the pairs the value (or the structure that gives it) is already in the literature, one is partly there, and for six it was not found in a limited search; the paper says, pair by pair, what was found. No value is claimed to be new. This package offers machine-checkable exact certificates and a formal soundness theorem, not new values.

## What is and is not machine-checked

- **Lean 4 + Mathlib** (`lean/`): a certificate of the real kind implies lim max‖A_w‖^(1/N) = inf max‖A_w‖^(1/N) = λ (`algebraic_barabanov_jsr_exact`); soundness of the integer checker (`soundness_of_checkBarabanovCert`); a lower bound for the complex case (`elliptic_plane_lower_bound`); an irrationality lemma (`irrational_of_noProjRootMod`).
- **Five pairs proved end to end in the Lean kernel**, without `native_decide`: `euler_m3` (row 5), `dgl_4pt_w3_32` (row 1), `bjp_cap_3d` (row 7), `cdf_3_5_wavelet` (row 4), `daubechies_db2` (row 12).
- **The other nine pairs** are checked only by the two verifiers in `verify/`.
- **Not machine-checked:** the upper bound for the two complex certificates (a short lemma proved in the paper); irreducibility of the minimal polynomials in Lean (the verifiers check it); any Hölder or regularity exponent; the identification of the matrices with the schemes and filters they are named after; the correctness of the verifiers themselves.
- Some certificate titles inside `data/jsr_suite.json` name a source ("Blondel–Jungers–Protasov", "Guglielmi–Protasov benchmark", "First C^1 Daubechies wavelet"). These labels are historical and several are not supported by the literature; see Section 4 of the paper, which is authoritative.

## Files

| Path | Contents |
|---|---|
| `paper/` | LaTeX source and PDF |
| `data/jsr_suite.json` | The 14 certificates (all numbers are exact rationals written as strings) |
| `verify/verify_jsr_py.py` | Verifier 1: Python 3 standard library, `Fraction` arithmetic in Q[x]/(p) |
| `verify/verify_jsr_cpp.cpp` | Verifier 2: C++20, own big-integer/rational code, companion-matrix arithmetic |
| `verify/run_verify.sh` | Runs both verifiers, and Lean if available |
| `lean/` | Lean 4 sources, `lakefile.lean`, `lean-toolchain` (4.34.1), `lake-manifest.json` (Mathlib pinned) |
| `logs/run_verify.log` | Output of `verify/run_verify.sh` on this package |
| `logs/lean_build_package.log` | `lake build` and axiom audit of exactly the Lean sources in `lean/` |
| `logs/lean_build_campaign.log` | `lake build` and axiom audit of the original working project. It also lists six items about a 12-dimensional lattice; those are unrelated to this paper, one of them is conditional on an unproved hypothesis, and their source file is not included here |

The two verifiers share no code and use different exact-arithmetic methods, but they follow the same certificate format and the same list of checks.

`lean/X56JSR/KernelChecker.lean` and `lean/X56JSR/CertData.lean` still contain a few definitions (`checkD031GramCongruence`, `d031*`) for that unrelated lattice computation. Nothing in this package uses them.

## Running the checks

From the top directory:

```bash
bash verify/run_verify.sh
```

This needs `python3` and a C++20 compiler (`c++`, `clang++` or `g++`; set `CXX` to choose). It takes under a minute. The compiled verifier is built in a temporary directory and removed.

The Lean step is skipped, with a message, unless `lake` is on the PATH and Mathlib has been fetched into `lean/.lake`. To run it:

```bash
cd lean && lake exe cache get && lake build && lake env lean --run audit_axioms.lean
```

Run `lake` from inside `lean/` so that the pinned toolchain is used.

Code is MIT-licensed (`LICENSE`). The paper is CC BY 4.0.
