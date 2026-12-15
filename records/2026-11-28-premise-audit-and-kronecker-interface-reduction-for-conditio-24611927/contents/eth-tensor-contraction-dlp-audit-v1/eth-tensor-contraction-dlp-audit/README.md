# Premise Audit and Kronecker Interface Reduction for Conditional Subexponential Discrete-Logarithm Preprints

Preprint source, PDF, verification scripts, and path-scrubbed build logs for D-061 (A. R. Pullagurla, November 28, 2026).

## Contents

- `paper/main.tex`: LaTeX manuscript
- `paper/main.pdf`: Compiled PDF preprint
- `verify/verifier_v1_py.py`: Verifier V1 (Python standard library `int` and `fractions.Fraction` only; zero floats)
- `verify/verifier_v2_cpp.cpp`: Verifier V2 (C++20 with custom `2^30`-limb `BigUInt`; zero floats)
- `verify/run_verify.sh`: Single-command runner for V1 and V2
- `logs/run_verify.log`: Output of `bash verify/run_verify.sh`
- `logs/oai_subexp_axioms.txt`: `lake build OAI.Algorithms.SubexponentialSAT.Main` (`12,014` jobs) and `#print axioms` output (local paths stripped)
- `LICENSE`: MIT license for code; manuscript and logs CC BY 4.0

## How to verify

```bash
bash verify/run_verify.sh
```

Runtime on an Apple M5 Max is `0.42 s` (`0.10 s` for V1 Python, `0.32 s` to compile and run V2 C++20).
