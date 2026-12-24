# Kernel-checked Lean 4 proofs of χ(ℝ⁵) ≤ 124, χ(ℝ⁶) ≤ 320 and χ(ℝ⁷) ≤ 832 (version 2)

Formalization record, version 2 (24 December 2026). The bounds, colourings and certificates are those published in
doi:10.5281/zenodo.24521413 (ℝ⁵), doi:10.5281/zenodo.24521608 (ℝ⁶) and doi:10.5281/zenodo.24523816 (ℝ⁷);
no new bound is claimed. Version 1 (doi:10.5281/zenodo.24864393) covered ℝ⁵ and ℝ⁶; version 2 adds ℝ⁷,
a bridge to the graph `Erdos704.unitDistanceGraph` of google-deepmind/formal-conjectures, and data checks in `verify/`.
Every finite check of the certificates is evaluated by the Lean kernel (`decide +kernel`); `native_decide` is not used.
Preprint, not peer reviewed. DOI of this version: 10.5281/zenodo.25601808.

Main theorems (namespace `ChiLean`):

```lean
theorem chi_R5_le_124_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 5) → Fin 124, ∀ p q, dist p q = 1 → f p ≠ f q
theorem chromaticNumber_R5_le_124_kernel : (unitDistGraph 5).chromaticNumber ≤ 124
theorem chi_R6_le_320_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 6) → Fin 320, ∀ p q, dist p q = 1 → f p ≠ f q
theorem chromaticNumber_R6_le_320_kernel : (unitDistGraph 6).chromaticNumber ≤ 320
theorem chi_R7_le_832_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 7) → Fin 832, ∀ p q, dist p q = 1 → f p ≠ f q
theorem chromaticNumber_R7_le_832_kernel : (unitDistGraph 7).chromaticNumber ≤ 832
```

`ChiLean/UpstreamBridge.lean` copies the definition `Erdos704.unitDistanceGraph` of google-deepmind/formal-conjectures
verbatim and proves `ChiLean.Upstream.dim_five_upper`, `dim_six_upper`, `dim_seven_upper`
(`(unitDistanceGraph n).Colorable k` for (n, k) = (5, 124), (6, 320), (7, 832)). These three statements are ours;
the upstream file has no statement for a fixed dimension.

`unitDistGraph n` (in `lean/ChiLean/Cert.lean`) is the graph on `EuclideanSpace ℝ (Fin n)` with
`p ~ q ↔ dist p q = 1`.

## Contents

| Path | What |
|---|---|
| `paper/` | the note (Markdown source, Figure 1 source and PDF) |
| `lean/` | Lean project: `lakefile.lean`, `lean-toolchain` (v4.34.1), `lake-manifest.json` (Mathlib `d13f23b7`), `ChiLean/*.lean` (241 modules), `AuditAxioms.lean` |
| `data/` | the certificates `r5-124/`, `r6-320/`, `r7-832/certificate.json`, byte-identical to those in the published archives |
| `tools/export_kernel_cert.py` | generates the Lean data files from a certificate (Python standard library) |
| `tools/gen_kernel7_split_shards.py` | writes the 7D halfspace and sublattice shard files from `Kernel7Data.lean` |
| `tools/regen_check.py` | regenerates the data and shard files and asserts they equal those in `lean/ChiLean/` |
| `verify/check_data.py` | exact checks of the three certificates outside Lean (checksums, index, colouring map, vertex norms) |
| `verify/stress.py` | second computation of the same numbers and five mutation tests |
| `logs/` | Lean build, axiom audit, regeneration, mutation and replay logs |
| `PRIOR_WORK_SWEEP_2026-12-24.md` | dated public search log |
| `SHA256SUMS` | checksums of all other files |

## How to verify

```bash
cd lean
lake exe cache get        # optional: fetch a prebuilt Mathlib if available for the pinned commit
lake build ChiLean.Kernel5 ChiLean.Kernel6 ChiLean.Kernel7 ChiLean.UpstreamBridge ChiLean.KernelTamper5
lake env lean --run AuditAxioms.lean      # expected: "AUDIT OK ...", exit code 0
cd ..
python3 tools/regen_check.py              # expected: "REGEN OK: ...", exit code 0 (about 2 minutes)
python3 verify/check_data.py              # expected: "DATA CHECK OK: 3 certificates", exit code 0
python3 verify/stress.py                  # expected: "STRESS OK: ...", exit code 0
```

Expected: the build ends with `Build completed successfully`; the `#print axioms` lines of the
main theorems read `[propext, Classical.choice, Quot.sound]`. Build time of the reported run: see
`logs/lean_build.log` and the note, Section 4.

`AuditAxioms.lean` exits with code 1 if any target theorem is missing or depends (transitively)
on an axiom other than `propext`, `Classical.choice`, `Quot.sound`; this includes `sorryAx` and the
axioms introduced by `native_decide`. It then prints the main statements as stored in the environment.

What is trusted: the Lean 4 kernel (including its GMP-accelerated natural-number arithmetic), Mathlib's
definitions, and the reader's check that the statements above mean χ(ℝⁿ) ≤ k. What is not trusted: the
data files and the exporter (a wrong one can only make the build fail).

## Licence

Code and data: MIT (see `LICENSE`), except the definition copied from formal-conjectures (Apache 2.0). Note: CC BY 4.0.
