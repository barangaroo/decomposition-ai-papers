# In every primitive solution of x² + y⁵ = w³ in nonzero integers, some prime divides w exactly once (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25557885. Preprint, not peer reviewed.

Let x, y, w be nonzero integers, of any signs, with gcd(y, w) = 1 and x² + y⁵ = w³. Then some prime divides w exactly once (Theorem 1); in other words |w| is never squarefull. Consequently x² + y⁵ ≠ ±z³ᵗ for nonzero coprime y, z and every t ≥ 2 (Corollary 2). The proof combines a height bound, max(|b|, |c|) < 2^420 for coprime solutions of x² + b + c = 0 with b 5-full and c 6-full (Theorem 3), with a kernel-checked search over a descent to reduced degree-12 binary forms (Proposition 4). All four statements are proved in Lean 4 on top of the openai/math Lean library at commit d8a83e95f2784780115951f4e26343f0de305676, which is imported as checked code; no statement of it is assumed. That library accompanies OpenAI's unrefereed preprints of 14 December 2026 (see lean/UPSTREAM.md). The author's earlier records assumed statements of two of them, "Absolute spectral height inequalities on the projective line" and "Beal's conjecture and primes of order three". The present proof uses only theorems proved in the library, does not claim that they coincide with theorems of the preprints, and assumes no statement of any preprint. OpenAI's unrefereed effective abc theorem (11 December 2026, Theorem A) already gives a tower-sized bound of the type of Theorem 3; the author's earlier record doi:10.5281/zenodo.25249813 (Theorem E(1) with k = 6) gives the smaller explicit bound max(x², |b|, |c|) < 2^377.766 for x ≠ 0, but only under hypotheses from the preprints. The new parts are the unconditional explicit bound 2^420 and the completed finite search. See paper/square-fifth-cube-simple-prime.pdf or the Markdown source beside it.

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws Figure 1.
- `lean/`: the Lean sources (81 proof files and the interface `CubeBase.lean`), `UPSTREAM.md` (pinned upstream modules, declarations and file hashes), `adapt.py`, `chunks.py` and `upstream.json` (regeneration of the adapted upstream files), `render.py` and `primes.json` (the untrusted hint table and its Lean rendering), `replay.py` (the replay), `replay.log` and `axioms.log` (the output of the replay for this record), `lean-toolchain`, and the Apache licence of the upstream library.
- `verify/`: the independent Python enumeration `stress.py` with its modules `scan.py`, `cross.py` and `oracle.py` (oracle.py regenerates the hint table and is not run by the checks), and the expected counts `counts.json` and `frames-Q.json`.
- `logs/`: logs of the Python check from a fresh unzip, and `axioms.log`.
- `PRIOR_WORK_SWEEP_2026-12-23.md`: the dated prior-work search (queries, channels, failed channels, our reading and the hits).

## How to verify

    shasum -a 256 -c SHA256SUMS

**Python.** Use Python 3.12 with python-flint 0.9, joblib and SymPy, with assertions enabled. Set PYTHON to that interpreter (or make it `python3`) and run

    cd verify && ${PYTHON:-python3} stress.py

The expected output is

    59411 absolute Hessians, 24257 hints, 8 optimized refusals, 12 mutations rejected

The run took 70.35 seconds on an Apple M5 Max with WORKERS=2 worker processes (the environment variable WORKERS sets the number; default 16), on a machine shared with other jobs. It rebuilds the reduced forms, enumerates all parameters below the height bound without the Lean code, checks that every value has a prime of exponent one (trial division up to 1025 or a hint whose primality and Lucas certificate it checks), recomputes the two budget inequalities of Theorem 3 in ball arithmetic, tests boundary cases, rejects 12 mutations and checks that 8 scripts refuse `python -O`. It does not check the Lean proof or the local estimates.

**Lean.** Use Lean 4.34.1 with `lean` and `leanchecker` on PATH, and a built checkout of https://github.com/openai/math at commit d8a83e95f2784780115951f4e26343f0de305676 (its `lean/` directory, with mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and the other dependencies of its lake manifest). Set LEAN_PATH to the compiled library directories of that checkout and its packages, and EDWARDS to its directory `lean/OAI/NumberTheory/Beal/Edwards`. Then run

    cd lean && python3 replay.py

The script checks the SHA-256 values of the six upstream files adapted by `adapt.py` (not of `Cyclic/FiberGlobal.lean`, adapted by hand in `Ed9Orbit.lean` and `HxOrbit.lean`; its hashes are in `lean/UPSTREAM.md`), regenerates the 28 adapted sources and compares them byte for byte with the archived ones, regenerates the hint modules from `primes.json`, rejects sources containing `sorry`, `axiom`, `admit`, `native_decide`, `unsafe` or `run_tac`, compiles the 82 modules in a new temporary directory without warnings, replays each with `leanchecker`, and requires the `#print axioms` reports in `axioms.log`: `propext`, `Classical.choice` and `Quot.sound` only, for `CubeBase.simple` (Theorem 1), `CubeBase.scaled` (Corollary 2), `CubeBase.cap` (Theorem 3), `OAI.NumberTheory.Beal.Edwards.Simple.finite2` (Proposition 4) and four intermediate theorems. The run for this record took 906.07 seconds with WORKERS=12 on an Apple M5 Max. FRESH=1 adds a replay of the whole import closure with `leanchecker --fresh`, which was not run for this record.

The statements in the paper are copied from `lean/CubeBase.lean`. The Lean check uses version 4.34.1, the version of the upstream library, and has not been replayed on a later kernel.

## Licences

The text is licensed CC BY 4.0. Original code is MIT licensed. Lean files that copy or adapt the openai/math library remain under the Apache License 2.0 and say so in their first lines (see LICENSE and lean/UPSTREAM.md). Lean, mathlib and the openai/math library are separate dependencies. Text and code were produced with substantial help from AI systems. The author directed the work.
