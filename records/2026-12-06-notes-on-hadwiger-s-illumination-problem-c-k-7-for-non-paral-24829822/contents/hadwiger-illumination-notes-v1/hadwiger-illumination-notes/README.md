# Notes on Hadwiger's illumination problem — verification archive

Aditya Reddy Pullagurla (decomposition.ai), 5 December 2026. Reserved DOI: 10.5281/zenodo.24829822. Preprint, not peer reviewed.

This archive accompanies the paper `paper/hadwiger-illumination-notes.pdf` (source: `paper/hadwiger-illumination-notes.md`). It contains:

| Path | Content |
|---|---|
| `paper/` | Paper source (Markdown, built with `pandoc --pdf-engine=tectonic`) and PDF |
| `lean/` | Lean 4 sources for Theorems 1–3 (no build directories) |
| `verify/` | Python checkers (standard library only, exact integer/rational arithmetic) |
| `data/k7star_vertices.txt` | The ten integer vertices of the polytope of Computational result 4 |
| `logs/` | Output of a fresh run from this archive (paths shortened) |
| `LICENSE` | Licences (see also the provenance note below) |

## What is checked by machine

- **Theorems 1–3** (c(K) ≤ 7 near the cube in dimension 3): Lean 4 proofs. `lean/Hadwiger3DC7Challenge.lean` holds the six statements (Mathlib definitions only, `sorry` placeholders); `lean/Hadwiger3DC7Solution.lean` proves them; `lean/Hadwiger3DC7Audit.lean` checks in the kernel that each proof has exactly the type of the corresponding statement and uses only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- **Computational result 4** (polytope K_7^* with k_c = 4 and L_S < 8): `verify/verify_hadwiger_3d_c7_exact.py` and the separately written `verify/cleanroom_k7star.py`.
- **Proposition 9** (13-vertex 4-polytope; every line has at least 9 lower-endpoint vertices): `verify/verify_p13_facets.py` (facets and extreme rays) and the independent `verify/verify_p13_lp.py` (exact simplex on vertex cones, no facets).
- **Example 7.1**: `verify/verify_section_example.py` checks the arithmetic used in the proof only.

Proposition 5, Theorems 6–7, Corollaries 2.1, 6.1, 6.2, Lemma 8 and the reduction step of Proposition 9 are proved in the paper and are not machine-checked.

## How to verify

Lean (Lean 4 v4.33.1, Mathlib v4.33.1 pinned in `lean/lake-manifest.json`; needs `elan`):

    cd lean
    lake exe cache get
    lake build Hadwiger3DC7Challenge Hadwiger3DC7Solution
    lake env lean Hadwiger3DC7Audit.lean
    cd .. && python3 verify/check_lean_sources.py

Expected: `Build completed successfully`; the only `sorry` warnings are the six statements of `Hadwiger3DC7Challenge.lean`; each of the six `#print axioms` lines lists only `propext`, `Classical.choice`, `Quot.sound`; the audit prints six `VERIFIED ... exact kernel Expr match` lines.

Python (3.9 or later, no packages):

    python3 verify/verify_hadwiger_3d_c7_exact.py      # ends: ALL EXACT INTEGER & RATIONAL CHECKS VERIFIED ...
    for m in 1 2 3 4 5 6 7 8; do python3 verify/verify_hadwiger_3d_c7_exact.py --mutate $m; done  # each exits 1
    python3 verify/cleanroom_k7star.py                 # ends: ALL CLEAN-ROOM INDEPENDENT VERIFICATION CHECKS PASSED
    python3 verify/verify_p13_facets.py                # maximum depth 4; at least 9 lower-endpoint vertices
    python3 verify/verify_p13_lp.py                    # no 5 vertices share a weak-step direction
    python3 verify/verify_section_example.py
    for s in verify_p13_facets verify_p13_lp verify_section_example; do python3 verify/$s.py --mutate; done  # each exits 1

Every "OK", "PASS" or "VERIFIED" line is printed only after `assert` statements; a failed assertion ends the script with exit status 1. Runtimes on an Apple M5 Max: Lean build a few minutes with the Mathlib cache (see `logs/lean_build.log`), audit under a minute; `verify_p13_lp.py` 20–30 s; every other script under 1 s. Exit codes and times of the fresh run are in `logs/run_summary.txt`.

What the scripts do not check: the proofs of the results listed above as proved in the paper; for Theorems 1–3 the first script only re-evaluates rational constants (the proofs are the Lean files).

## Provenance

`lean/Solution/` except `lean/Solution/Lassak/DualIllum.lean` is byte-identical to the corresponding files of the ancillary archive `hadwiger_3d_lean.tar.gz` of arXiv:2611.32334v2 (D. Aiger, S. Har-Peled, G. Žužić). The arXiv abstract pages of 2611.32334 (v1–v3) give the licence CC BY 4.0 (checked 5 December 2026); these files are redistributed unmodified under that licence, with this attribution, so that the project builds. `lean/Solution/Lassak/DualIllum.lean` is byte-identical to the file in our record doi:10.5281/zenodo.24763983. `lean/lean-toolchain` and `lean/lake-manifest.json` are those of the same project. All other files are by the author.

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.
