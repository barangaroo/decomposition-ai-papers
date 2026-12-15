# Minimal covering polytopes in R^3 with six facets are parallelepipeds, and other special cases of a conjecture of Lian and Xue

Author: Aditya Reddy Pullagurla (Independent Researcher). 2 December 2026.

Paper: `paper/lian-xue-special-cases.pdf` (source `.tex` beside it).

## What is claimed

1. **Theorem 1 (prose proof, in the paper).** A minimal covering polytope P in R^3 for a full-rank
   lattice Λ with exactly 6 facets is a parallelepiped that tiles R^3 by Λ (vol P = det Λ), and it has
   the boundary-vertex property of Lian–Xue, arXiv:2606.14584 (Conj. 3.3 in v1, Conj. 3.4 in v3).
   Tiling parallelepipeds are minimal covering bodies, so for d = 3 equality in the bound |F(P)| ≥ 2d
   of Codenotti–Freyer–Krivokuća (arXiv:2606.14442, Thm. 2.7) holds exactly for tiling parallelepipeds.
   The proof is a short corollary of CFK's proof of Thm. 2.7.
2. **Theorem 2 (prose step plus a Lean lemma).** Every minimal covering parallelotope in R^n tiles.
   This step may be folklore.
3. **Lean 4.** Nine declarations in `lean/X58MinimalCovering/LianXue.lean` (no `sorry`, no
   `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound` only). They are elementary
   special cases of the conjecture's conclusion (tiles, tile projections, lattice width ≤ 1, the
   Reeve-type bodies by width, an open-ray minimality certificate, a Fáry-triangle control).
   **None of them uses minimality.**
4. **Data, not a theorem.** 27 exact certificates (`data/x58_certificates.json`) accepted by two
   verifiers with separate code.

Not claimed: anything about the hard case of the conjecture (minimal covering bodies that neither tile
nor project onto a tile); any count of bodies beyond the 27 saved certificates. Two open questions are
posed in the paper (7 facets in R^3; 2d facets for d ≥ 4).

## Contents

| Path | What |
|---|---|
| `paper/` | paper (tex, pdf) |
| `verify/gate_6facet_check.py` | exact check of the finite and algebraic steps of Theorems 1–2 (standard library; written without reading the other verifiers) |
| `verify/verify_x58_py.py` | verifier V1 for the certificates (Python, `fractions.Fraction`) |
| `verify/verify_x58_cpp.cpp` | verifier V2 for the certificates (C++20, own big-rational type) |
| `data/x58_certificates.json` | 27 certificates (19 bodies in R^3, 8 in R^4), all numbers as rational strings |
| `lean/` | Lean 4 project: `lakefile.lean`, `lean-toolchain` (v4.34.1), `lake-manifest.json` (Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`), `X58MinimalCovering/LianXue.lean` |
| `logs/` | logs of the runs listed below; `logs/rerun_unzipped/` is the run from the unpacked archive |
| `gate/gate_manifest.json` | commands, exit codes, wall times and sha256 of the review runs |
| `run_verify.sh` | runs the 6-facet check and V1 (`RUN_V2=1` adds V2) |

## How to verify

Times on an Apple M5 Max, Python 3.9, Apple clang 21.

```
python3 -I verify/gate_6facet_check.py                          # ~25 s, ends "GATE 6-FACET CHECK: PASS"
python3 -I verify/verify_x58_py.py data/x58_certificates.json    # ~55 s, ends "VERIFIER V1 RESULT: PASS (5/5 controls, 27/27 certificates, 10/10 tampers rejected; ...)"
clang++ -O3 -std=c++20 verify/verify_x58_cpp.cpp -o v2 && ./v2 data/x58_certificates.json   # ~16 min, "VERIFIER V2 RESULT: PASS (6/6 controls, 27/27 certificates, 10/10 tampers rejected ...)"
cd lean && lake build && lake env lean X58MinimalCovering/LianXue.lean   # prints 9 axiom lists
```

Expected 6-facet check output: 195 labelled simplicial 2-spheres on 6 vertices, 2 isomorphism classes
(facet sizes (3,3,4,4,5,5): 180 labellings, all eliminated; (4,4,4,4,4,4): 15 labellings, all forced
to three antiparallel pairs); (STAR) on 3228 usable random rational 6-facet polytopes: 954
parallelepipeds satisfy it, 2274 others (1733 wedges) violate it; 2960 instances of the parallelotope
cone step.

## Logs

- `logs/lean_check.log`: the packaged `LianXue.lean` (sha256 in the log) re-elaborated with Lean v4.34.1;
  exit 0, 17 s, nine axiom lists, all standard.
- `logs/gate_rerun_lean_direct.log`: the same check on the file before its comments were edited (sha256
  `4595c5ba…`, see `gate/gate_manifest.json`). Only comments and docstrings changed: the outdated dataset ID
  was removed, a citation was corrected, and wording that claimed more than the theorems was removed. The
  code with comments stripped is identical.
- `logs/gate_rerun_V1.log`, `logs/gate_rerun_V2.log`, `logs/gate_6facet_check.log`: review runs of V1
  (55 s), V2 (945 s) and the 6-facet check (25 s), all exit 0.
- `logs/rerun_unzipped/`: the 6-facet check and V1 run again from a fresh unpacking of this archive.

Local absolute paths have been removed from the logs.

## Credits and license

The 6-facet argument builds on the proof of Thm. 2.7 in Codenotti, Freyer and Krivokuća,
arXiv:2606.14442. The conjecture and the Reeve-type bodies are due to Lian and Xue, arXiv:2606.14584.
Programs, the Lean file and the text were produced with substantial help from AI assistants, including
Claude (Anthropic); the author directed the work.

Text, data and logs: CC BY 4.0. Code: MIT. See `LICENSE`.
