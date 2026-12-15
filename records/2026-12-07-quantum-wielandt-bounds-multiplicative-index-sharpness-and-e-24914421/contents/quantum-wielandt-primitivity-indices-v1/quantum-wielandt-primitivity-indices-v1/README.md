# Quantum Wielandt Bounds, Multiplicative-Index Sharpness, and Exact Primitivity Indices in Low Dimensions

**Author:** Aditya Reddy Pullagurla (decomposition.ai)  
**Date:** 2026-12-07 (Preprint, not peer reviewed)  
**Verification:** Lean 4.33.1 (`QuantumWielandt` & `BistochasticWielandt`, 20 headline theorems, 4,375 lines, zero `sorry`, standard axioms only) + two independent exact-arithmetic Python verifiers (symbolic SymPy/rational and zero-dependency standard library, 10/10 mutation checks each).

## Package contents

| Path | Description |
|---|---|
| `paper.md` | Complete 6-theorem preprint source (Markdown + LaTeX math, Pandoc/Tectonic ready) |
| `paper.pdf` | Compiled PDF preprint (18 pages) |
| `SELF_CHECK.md` | Release self-check: prior-work audit, log-to-claim alignment, `claim_check` justifications, and applied revisions |
| `verify/verify_t3_sympy.py` | Symbolic SymPy + exact `Fraction` / `Q(sqrt(2))` verifier covering Theorems 1--6 + 10 computation-level mutation checks |
| `verify/verify_t3_cleanroom_stdlib.py` | Independent zero-third-party-dependency Python stdlib verifier (`Fraction`, `Q(i)`, `Q(sqrt(2))`, `Q(sqrt(6))`) covering Theorems 1--6 + 10 mutation checks |
| `logs/verify_t3_sympy.log` | Fresh execution log and wall-clock runtime of `verify/verify_t3_sympy.py` |
| `logs/verify_t3_cleanroom_stdlib.log` | Fresh execution log and wall-clock runtime of `verify/verify_t3_cleanroom_stdlib.py` |
| `lean/QuantumWielandt/` | Lean 4 project `QuantumWielandt` (3,175 lines, 13 headline theorems) |
| `lean/BistochasticWielandt/` | Lean 4 project `BistochasticWielandt` (1,200 lines, 7 headline theorems) |
| `logs/lean4_build_and_axioms.log` | Fresh `lake build` and `AuditAxioms.lean` transcripts for both Lean 4 projects |
| `logs/claim_check.log` | `claim_check.py` audit transcript on `paper.md` and `README.md` |
| `logs/cite_check.log` | `cite_check.py` live arXiv/DOI lookup transcript on `paper.md` and `README.md` |

## Main theorems summarized

1. **Theorem 1 (Ekblad 2026 refutation and $D = 2$ four-tier hierarchy; Parts 1--2 Lean 4 verified at $D = 2$):** Explicit two-Kraus primitive unital CP map $\phi_2$ with $q(\phi_2) = 3 > 2 = 2(2-1)^2$, refuting Theorems A and B of Ekblad (doi:10.1016/j.laa.2025.11.014, arXiv:2504.21638v3; same qubit map independently given in Vats, unreviewed Zenodo preprint, Dec. 2--3, 2026, doi:10.5281/zenodo.24737246, Proposition 6.1); localization to the non-tracial trace step in Corollary 3.4; Corollary 3.6 failure by $+D$ in every $D \ge 2$; and exact hierarchy $q_{\mathrm{bistoch}}(2) = 2 < q_{\mathrm{CPTP}}(2) = q_{\mathrm{2\text{-}pos}}(2) = q_{\mathrm{Schwarz}}(2) = w(2) = 3 < q_{\mathrm{pos}}(2) = 4$.
2. **Theorem 2 (All-$D$ CPTP primitivity law; Lean 4 verified for all $D \ge 2$):** Explicit two-Kraus CPTP family $\mathcal{E}_D$ (independently given in Vats, doi:10.5281/zenodo.24737246, Theorem 4.1, building on the numerical semigroup $\langle D-1, D \rangle$ used by Yu, doi:10.5281/zenodo.24562446) with closed-form tridiagonal Perron--Frobenius state $\varrho_D = (2D-1)^{-1}(I_D + A_D)(I_D + A_D)^* \succ 0$ attaining $q(\mathcal{E}_D) = q(\mathcal{E}_D^*) = i(\mathcal{E}_D) = w(\{A_D, B_D\}) = D^2 - D + 1$ for every $D \ge 2$.
3. **Theorem 3 (All-$D$ multiplicative-index sharpness; Lean 4 verified for all $D \ge 2$):** Explicit primitive bistochastic family $\Phi_D^{\mathrm{bistoch}}$ attaining $\kappa(\Phi_D^{\mathrm{bistoch}}) = 2D - 2$, matching Jaques--Rahaman (arXiv:1710.00427v3, Theorem 3.6) and Rahaman (arXiv:1807.06872v2, Corollary 3.14 and Remark 3.15).
4. **Theorem 4 (All-$D$ bistochastic strict growth, singular channels, and Krylov Frobenius law; Parts A and B Lean 4 verified):** Unconditional strict growth $\dim(S^1) < \cdots < \dim(S^{w(\Phi)}) = D^2$ and $q(\Phi) \le w(\Phi) \le D^2 - \dim(S) + 1 \le D^2 - 1$ for every primitive bistochastic channel via a Wedderburn-free Hilbert--Schmidt identity (with explicit non-bistochastic CPTP counterexamples at $D = 4$ and $D = 5$ showing sharpness of bistochasticity); explicit 3-Kraus completely singular primitive bistochastic channels in every $D \ge 3$ (with $\dim(S) \ge 3$ mandatory); and $q(\Phi) \le w(\Phi) \le D^2 - 2D + 2$ for all rank-1 dephasing bistochastic maps ($\mathcal{M}_\Phi \cong M_{D-1} \oplus \mathbb{C}$).
5. **Theorem 5 (Exact $D = 3$ quantum Wielandt dichotomy; Part 2 computer-assisted):** $q_{\mathrm{bistoch}}(3) = 5 < q_{\mathrm{CPTP}}(3) = i_{\mathrm{CPTP}}(3) = w(3) = 7$ over $\mathbb{C}$ (improving Sanz et al., arXiv:0909.5347v2, $72$ at $d = 2$ and Shitov's bound $11$ in *Ann. Henri Poincaré*, 2026, doi:10.1007/s00023-026-01728-6, to exact $w(3) = 7$, strengthening $q_{\mathrm{CPTP}}(3) = 7$ of Vats, Theorem 3.1).
6. **Theorem 6 ($D = 4$ bistochastic Schwarz ceiling):** $q(\Phi) \le 10$ for every primitive bistochastic Schwarz map on $M_4(\mathbb{C})$, giving $8 \le q_{\mathrm{bistoch}}(4) \le 10 < 13 \le q_{\mathrm{CPTP}}(4)$ with exact $\mathbb{Q}(\sqrt{2})$ verification of $q(\Phi_4^{\mathrm{bistoch}}) = i(\Phi_4^{\mathrm{bistoch}}) = 8$ (cf. Vats, Theorem 5.1, for $q_{\mathrm{bistoch}}(4) \ge 8$; contrasting with Lewin's classical $4 \times 4$ doubly-stochastic maximum exponent $5$, *Math. Z.* 137, 1974, doi:10.1007/bf01213932, independently confirmed across all $7{,}443$ Birkhoff patterns).

## How to reproduce verification

All commands below were tested on Apple Silicon macOS (single-threaded Python 3.12 and Lean `v4.33.1` with Mathlib `v4.33.1`).

### 1. Exact Python verifiers (run from `release/`)

```bash
python3 verify/verify_t3_sympy.py
python3 verify/verify_t3_cleanroom_stdlib.py
```

- `verify/verify_t3_sympy.py` requires Python 3.10+ and `sympy`. Expected exit code `0`, recorded runtime `7.61 s`, ending with `VERIFICATION COMPLETE: Theorems 1-6 and 10/10 mutation checks succeeded (exit 0).`
- `verify/verify_t3_cleanroom_stdlib.py` uses Python standard library only (zero third-party dependencies). Expected exit code `0`, recorded runtime `0.85 s`, ending with `VERIFICATION COMPLETE: All stdlib checks and 10/10 mutation tests succeeded (exit 0).`

### 2. Lean 4 kernel build and axiom audit

From the root of this package (`lean/QuantumWielandt/`: 3,175 lines, 13 headline theorems; `lean/BistochasticWielandt/`: 1,200 lines, 7 headline theorems). Run `lake exe cache get` first in each project to fetch prebuilt Mathlib:

```bash
(cd lean/QuantumWielandt && lake exe cache get && lake build && lake env lean AuditAxioms.lean)
(cd lean/BistochasticWielandt && lake exe cache get && lake build BistochasticWielandt && lake env lean AuditAxioms.lean)
```

Expected result: both `lake build` invocations succeed with 0 errors and 0 warnings, and both `AuditAxioms.lean` runs report that all 20 headline theorems depend exclusively on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`).

### 3. Rebuilding `paper.pdf`

```bash
pandoc paper.md -o paper.pdf --pdf-engine=tectonic
```

## Scope and AI disclosure

The Lean 4 formalizations cover Theorems 1 (Parts 1--2 at $D = 2$), 2 (all $D \ge 2$ primitivity and $\varrho_D \succ 0$), 3 (all $D \ge 2$ multiplicative-domain characterization and $\kappa = 2D - 2$), 4A (strict growth and $D^2 - \dim(S) + 1$ bound under eventual injectivity), and 4B (bistochasticity and complete singularity of $\Phi_D^{\mathrm{sing}}$). Remaining components (including Theorem 1 Part 2 for $D \ge 3$ and Part 3, $\det(\varrho_D)$/$w(\{A_D, B_D\})$, primitivity of $\Phi_D^{\mathrm{bistoch}}$ and $\Phi_D^{\mathrm{sing}}$, Theorem 4C, Theorem 5, and Theorem 6) are proved in prose, with exact symbolic and rational polynomial determinant certificates in Python for Theorem 5 Part 2, exact $\mathbb{Q}(\sqrt{2})$ verification of $q(\Phi_4^{\mathrm{bistoch}}) = 8$, and exhaustive Boolean enumeration confirming Lewin (1974). Open problems are itemized in Section 5 of `paper.md`.

Text and code were produced with substantial help from AI systems; the author directed the work.
