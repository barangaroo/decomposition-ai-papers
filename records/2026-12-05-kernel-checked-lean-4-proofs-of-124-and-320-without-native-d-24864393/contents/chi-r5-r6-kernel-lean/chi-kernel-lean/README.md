# Kernel-checked Lean 4 proofs of χ(ℝ⁵) ≤ 124 and χ(ℝ⁶) ≤ 320

Formalization record. The bounds, colourings and certificates are those published in
doi:10.5281/zenodo.24521413 (ℝ⁵) and doi:10.5281/zenodo.24521608 (ℝ⁶); no new bound is claimed.
Here every finite check of the certificate is evaluated by the Lean kernel (`decide +kernel`);
`native_decide` is not used.

Main theorems (namespace `ChiLean`):

```lean
theorem chi_R5_le_124_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 5) → Fin 124, ∀ p q, dist p q = 1 → f p ≠ f q
theorem chromaticNumber_R5_le_124_kernel : (unitDistGraph 5).chromaticNumber ≤ 124
theorem chi_R6_le_320_kernel :
    ∃ f : EuclideanSpace ℝ (Fin 6) → Fin 320, ∀ p q, dist p q = 1 → f p ≠ f q
theorem chromaticNumber_R6_le_320_kernel : (unitDistGraph 6).chromaticNumber ≤ 320
```

`unitDistGraph n` (in `lean/ChiLean/Cert.lean`) is the graph on `EuclideanSpace ℝ (Fin n)` with
`p ~ q ↔ dist p q = 1`.

## Contents

| Path | What |
|---|---|
| `paper/` | the note (Markdown source and PDF) |
| `lean/` | Lean project: `lakefile.lean`, `lean-toolchain` (v4.34.1), `lake-manifest.json` (Mathlib `d13f23b7`), `ChiLean/*.lean` (33 modules), `AuditAxioms.lean` |
| `data/` | the certificates `r5-124/certificate.json`, `r6-320/certificate.json`, byte-identical to those in the published archives |
| `tools/export_kernel_cert.py` | generates the Lean data files from a certificate (Python standard library) |
| `tools/regen_check.py` | regenerates the data files and asserts they equal those in `lean/ChiLean/` |
| `logs/` | build, axiom audit, regeneration and mutation-test logs of the run reported in the note |
| `SHA256SUMS` | checksums of all other files |

## How to verify

```bash
cd lean
lake exe cache get        # optional: fetch a prebuilt Mathlib if available for the pinned commit
lake build ChiLean.Kernel5 ChiLean.Kernel6 ChiLean.KernelTamper5
lake env lean --run AuditAxioms.lean      # expected: "AUDIT OK ...", exit code 0
cd ..
python3 tools/regen_check.py              # expected: "REGEN OK: 21 generated files identical ...", exit code 0
```

Expected: the build ends with `Build completed successfully`; the `#print axioms` lines of the
four main theorems read `[propext, Classical.choice, Quot.sound]`. Runtime of the reported run
(with Mathlib already built): see `logs/build.log` and the note, Section 4.

`AuditAxioms.lean` exits with code 1 if any target theorem is missing or depends (transitively)
on an axiom other than `propext`, `Classical.choice`, `Quot.sound`; this includes `sorryAx` and the
axioms introduced by `native_decide`. It then prints the four main statements as stored in the
environment. Two mutation tests (`logs/mutation.log`, `logs/mutation_sublattice.log`) show that
changing one integer of the ℝ⁵ data makes the build fail.

What is trusted: the Lean 4 kernel (including its GMP-accelerated natural-number arithmetic), Mathlib's definitions, and the reader's check that the
statements above mean χ(ℝⁿ) ≤ k. What is not trusted: the data files and the exporter (a wrong
one can only make the build fail).

## Licence

Code and data: MIT (see `LICENSE`). Note: CC BY 4.0.
