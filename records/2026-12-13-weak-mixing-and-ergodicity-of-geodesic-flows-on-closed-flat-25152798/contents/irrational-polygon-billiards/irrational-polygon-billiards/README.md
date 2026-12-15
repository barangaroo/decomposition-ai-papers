# Weak Mixing and Ergodicity of Geodesic Flows on Closed Flat Cone Surfaces and Multiply-Connected Polygonal Billiards

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-13. doi:10.5281/zenodo.25152798. Preprint, not peer reviewed.

## What this archive contains

The paper proves its main results analytically on paper (not formalized in a proof assistant), extending the unrefereed angular-Fourier spectral telescope and two-limit transverse-rigidity framework of OpenAI (October 5, 2026, `openai/math` commit `0a7d702ba`, for triangles $N = 3$) and Forni--Moll (`arXiv:2510.18128v1`):

1. **Theorem 1 (Closed oriented flat cone surfaces):** On any closed (compact, without boundary), connected, oriented flat cone surface $(\overline{M}, V)$ with a finite singular set $V$ and strictly positive cone angles $\Theta_v > 0$, the unit-speed geodesic flow $\Psi_t$ on $(SM, \nu)$ is weakly mixing if and only if it is ergodic, if and only if the rotational holonomy group $\operatorname{hol}(\pi_1(M)) \subset SO(2)$ is infinite.
2. **Corollary 2 (Bounded open connected polygonal domains and simple $N$-gons):** On any bounded, open, connected polygonal domain $Q \subset \mathbb{R}^2$ with finitely many edges (including simple convex and non-convex $N$-gons for $N \ge 3$, domains with polygonal holes, and domains with slits), via the oriented flat double identity $\operatorname{hol}(\pi_1(M)) = G \cap SO(2)$ (Lemma 9) and an elementary planar Green's theorem elimination of $\lambda \neq 0$ (Proposition 10), the unit-speed billiard flow $\Phi_t$ on $(Q \times S^1, \mu)$ is weakly mixing if and only if it is ergodic, if and only if the linear edge-reflection group $G \subset O(2)$ is infinite; for simple $N$-gons, this holds if and only if at least one interior angle is an irrational multiple of $\pi$. Zero-frequency ($\lambda = 0$) ergodicity of simple irrational polygons (and the resulting negative answer to Gutkin's Open Problem 8, `arXiv:1301.2547v1`, Section 4) was already publicly claimed on October 15, 2026 in AIM Problem 142 / PR #170 (`github.com/MColbrook/AIM`); Corollary 2 upgrades simple-polygon ergodicity to weak mixing ($\lambda \neq 0$) and extends both ergodicity and weak mixing to multiply-connected domains with holes and slits (addressing part (3) of Katok's 2004 Problem 3; orbit growth rate is not addressed).
3. **Appendix A (Standalone planar Euclidean constructions, not used in proving Theorem 1 or Corollary 2):** Theorem 12 constructs the Symmetric Lozenge Dual-Kernel $(T_i^{(1)}, T_i^{\mathrm{sym}})$ for simple polygons and simple polygons minus finitely many pairwise disjoint closed simple polygonal holes (excluding slits $\alpha = 2\pi$) and proves properties (P1)--(P5) under $0 < \varepsilon < \frac{1}{2}\eta_{\min}$. Proposition 13 proves an obtuse-angle-corrected convex $N$-gon wall-isolation bound $K_{\mathrm{conv}}(Q)$.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and compiled PDF. |
| `verify/verify.py` | Auxiliary numerical sanity suite for **Appendix A (Theorem 12) and Proposition 10** across 11 simple polygons (`P1`--`P4`, `Adv1`--`Adv6`), one rotated-hole domain ($(0,3)^2$ minus a $\sqrt{2}$-rotated square hole), worst-case seam gluing, high-density local adjoints (`dx <= eps / 3`, `nz >= 200`), cutoff $O(1)$ energy, Green's theorem offsets, Cauchy--Riemann cancellation, and the spectral telescope. |
| `verify/stress.py` | Auxiliary independent recomputation and adversarial stress suite for **Appendix A (Theorem 12, Proposition 13) and Proposition 10**: exact rational-arithmetic (`fractions.Fraction`) Green's theorem and slit-bank cancellation checks across 5 rational domains, independent Route-B winding-number containment and explicit scalar-loop $T^{\mathrm{sym}}$ symmetry, 3-gap hole-domain `(P1)/(P2)` checks at $\varepsilon = 0.499\,\eta_{\min}$, obtuse-angle convex wall isolation $K_{\mathrm{conv}}(Q)$, boundary cases (finite-group invariant, disconnected bowtie, `Adv3` at $\varepsilon = 0.45\,\eta_{\min}$), 8 adversarial mutations and hypothesis exclusions (including widened lozenge angle `M7` at $\theta_i = 0.60 \times \text{wedge} > 0.5 \times \text{wedge}$), and subprocess `python3 -O` refusal checks. |
| `lean_audit/` | Independent local Lean `v4.34.1` audit strictly of the **upstream** `openai/math` (`commit 0a7d702ba`) triangle ($N = 3$) ergodicity declarations (`OAI.Dynamics.TriangleBilliards.Main`: `check_billiards.lean`, `axioms.log`, `leanchecker_billiards.log`, `README.md`; standard axioms `[propext, Classical.choice, Quot.sound]` only, `leanchecker` exit `0`). Does not formalize Theorem 1, Corollary 2, or Appendix A. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `optimized_refused.log`, `checksums.log`) with local machine paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-13.md` | Dated prior-work search log covering arXiv, OpenAlex, Zenodo, GitHub (including `openai/math` and `MColbrook/AIM` Problem 142 / PR #170), Hexagon, Palomar, and the web (live web/registry queries conducted on 2026-12-13 are not offline-reproducible). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (original code) and CC BY 4.0 (original text and logs). |

## How to verify

Requirements: Python 3.9 or later with `numpy` installed and assertions enabled (do not pass `-O`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
```

Expected key summary lines:

```text
VERIFICATION_CORE_COMPLETE: 11 polygons (5 core + 6 adversarial) + rotated hole + Fourier/telescope checks satisfied (0 failures)
STRESS_SUITE_COMPLETE: exact rational Green/slit + Route-B + hole P1/P2 + obtuse K_conv + boundary + 8 mutations rejected + -O refusal (0 failures)
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`): `verify.py` under 4 s, `stress.py` under 2 s.

## What the programs do and do not check

The proofs of Theorem 1, Corollary 2, Lemmas 3--9, Proposition 10, Theorem 12, and Proposition 13 are analytic proofs on paper and do not depend on computer code. The Python programs in `verify/` provide auxiliary numerical sanity checks (plus exact rational-arithmetic Green's theorem checks on five domains, independent Route-B recomputations, 3-gap hole-domain `(P1)/(P2)` checks at $\varepsilon = 0.499\,\eta_{\min}$, and 8 adversarial hypothesis-exclusion tests `M1`--`M7`) strictly for **Appendix A (Theorem 12, Proposition 13) and Proposition 10**; they are **not** evidence for Theorem 1 or Corollary 2, do not formally verify any paper proof, and do not check Lean 4 code. Both scripts refuse execution under `python3 -O` and print their summary lines only after all assertions succeed.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
