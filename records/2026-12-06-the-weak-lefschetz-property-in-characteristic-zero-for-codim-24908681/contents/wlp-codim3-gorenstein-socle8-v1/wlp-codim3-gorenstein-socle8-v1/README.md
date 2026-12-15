# Codimension-Three Artinian Gorenstein Weak Lefschetz Property ($d \le 8$) and Arbitrary-Sperner Slope-Two Peaks — Release Package

**Author:** Aditya Reddy Pullagurla (`decomposition.ai`)  
**Date:** `2026-12-07` · Preprint, not peer reviewed

This package accompanies the preprint *The Weak Lefschetz Property in Characteristic Zero for Codimension-Three Artinian Gorenstein Algebras of Socle Degree at Most Eight and Arbitrary-Sperner Slope-Two Peaks* (`paper/paper.md` / `paper/wlp-codim3-gorenstein-socle8.pdf`; preprint, not peer reviewed).

## Contents

- `paper/paper.md` — Full manuscript in Markdown/LaTeX.
- `paper/wlp-codim3-gorenstein-socle8.pdf` — Compiled PDF built directly from `paper.md` via `pandoc` + `tectonic`.
- `LICENSE` — CC BY 4.0.
- `verify/` — Four standalone exact verification scripts (zero floating-point arithmetic; every status line guarded by explicit Python `assert` statements):
  - `verify/verify_unified_a2.py` — Unified SymPy ($\mathbb{Q}$) + exact $\mathbb{F}_p$ verifier covering Type S9-Min, Type 1 ($7\times 7$), and Type 0 ($a = 2, 3, 4, 5$) plus Sperner controls and 5 built-in mutation tests (`7/7` suites, `1.71s`).
  - `verify/verify_cleanroom_stdlib.py` — Independent second verifier using **only the Python standard library** (`fractions.Fraction` and exact $\mathbb{Q}(\sqrt{3})$; zero SymPy, zero NumPy, zero floats), covering $a = 2, 3, 4, 5$ including Macaulay Hilbert functions over $\mathbb{Q}$ for all five surviving $a = 4$ orbits, exact $\mathbb{Q}(\sqrt{3})$ rank $11$ at $c = (3 \pm \sqrt{3})/6$, all eight exact $a = 5$ multivariate polynomial identities, and 6 built-in computation-level mutation tests (`5/5` checks, `0.95s`).
  - `verify/verify_a4_a5_complete.py` — SymPy ($\mathbb{Q}$) verifier covering the $a = 4$ discriminant-quartic classification (Gröbner-basis degrees $\deg(W_q) = 6, \deg(Z_{q^2}) = 18 \ne 15$ across all 5 surviving orbits and symbolic $12\times 12$ / $11\times 11$ minors), the independent second $a = 5$ proof (Remark 3.3: $\mathrm{Pf}_6(M_5)$, 6 $SL_2$-orbits, Bezoutiant identity, L'Hôpital ratio $+4$, ODE, and all five denominator-free polynomial cofactors over $\mathbb{Q}[14\text{ params}]$), and 2 built-in mutation tests (`5.48s`).
  - `verify/verify_sperner_theorems.py` — Pure Python standard-library exact modular linear-algebra verifier over $\mathbb{F}_{101}, \mathbb{F}_3, \mathbb{F}_5$ covering the 3-Case Quadric Lemma (Lemma 3.6), Theorem 4 (15 explicit dual forms up to $(d, s) = (13, 19)$ across all three conic types), characteristic-$p$ sharpness $R/(x^2, y^p, z^p)$ at $p = 3, 5$ (Remark 3.7), Proposition 5 ($H^*(m)$ Pfaffians for $m = 4, 5, 6$), the cubic slope-2 obstruction (Section 3.8.6), and Theorem 6 induction arithmetic for $d = 7, \dots, 40$ (`6/6` suites, `0.65s`).
- `logs/` — Fresh execution logs from running all four scripts in `verify/`:
  - `logs/verify_unified_a2.log`
  - `logs/verify_cleanroom_stdlib.log`
  - `logs/verify_a4_a5_complete.log`
  - `logs/verify_sperner_theorems.log`

## Requirements and Rerun Instructions

- `verify/verify_cleanroom_stdlib.py` and `verify/verify_sperner_theorems.py` require **Python 3.9+** with standard library only (no external packages).
- `verify/verify_unified_a2.py` and `verify/verify_a4_a5_complete.py` require **Python 3.9+** and **SymPy**.

Run all four verifiers from this directory:

```bash
python3 verify/verify_unified_a2.py
python3 verify/verify_cleanroom_stdlib.py
python3 verify/verify_a4_a5_complete.py
python3 verify/verify_sperner_theorems.py
```

All four commands exit with status `0` (total combined runtime under `10s` on Apple Silicon, single-threaded).

## What the Verifiers Check (and Do Not Check)

The scripts verify every matrix-rank, determinant, Pfaffian, transvectant, minor, Gröbner-basis / Macaulay Hilbert-function degree, polynomial-cofactor, and finite-field example/sharpness calculation used in Section 3 of `paper.md`. Geometric, cohomological, and commutative-algebra steps (such as $\mu$-semistability, Grauert–Mülich splitting, Auslander–Buchsbaum purity, Bézout's theorem, prime avoidance, Hilbert–Burch exactness, and the Boij–Migliore–Miró-Roig–Nagel–Zanello Corollary 2.5 reduction) are proved on paper and are not formalized in a proof assistant.

## Rebuilding the PDF (from `paper/`)

```bash
pandoc paper.md -o paper.pdf --pdf-engine=tectonic \
  -V geometry:margin=0.9in -V fontsize=10pt \
  -V header-includes='\usepackage{amsmath,amssymb,amsthm,mathtools}\AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}'
```

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
