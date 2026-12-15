# Prior-Work Sweep: Weak Mixing and Ergodicity of Geodesic Flows on Closed Flat Cone Surfaces and Multiply-Connected Polygonal Billiards

- **Sweep Date:** 2026-12-13
- **Package:** `irrational-polygon-billiards` (`doi:10.5281/zenodo.25152798`)
- **Channels Covered:** Verbatim inspection of OpenAI Math Release TeX and Lean 4 sources (`openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`) and AIM Problem Catalogue (`MColbrook/AIM`, Problem 142 / PR #170 and companion AI review `142-independent-zero-frequency-review.md`); manual web and registry sweep across **arXiv** (`math.DS`, including `2609.*`--`2612.*`), **OpenAlex**, **Zenodo**, **GitHub** (`openai/math`, `MColbrook/AIM`, `oai-math-revised`, `formal-conjectures`, `argus-mathematics`, `Foundation-0`), Hexagon (`hexagonmath.org`), Palomar (`palomar-registry.org`, `palomar.ai`), MathOverflow, XSci, OpenReferee, and Axiomatic AI.
- **Tooling Note:** Automated outbound HTTPS calls from `prior_work.py` and `gh` encountered a local sandbox TLS certificate error (`SSL: CERTIFICATE_VERIFY_FAILED` / untrusted x509 for `api.github.com`) across 23 channel queries (`polygonal billiards irrational angle ergodicity`, `ergodicity of billiards in polygons irrational`, `weak mixing polygonal billiards irrational`, `Katok polygonal billiard ergodicity`, `convex polygon billiard ergodic irrational`, OpenAlex citers/later works of `10.2307/1971280`, `10.1070/SM1997v188n03ABEH000211`, `arXiv:2510.18128`, and GitHub code/PR searches for `TriangleBilliards` and `PolygonBilliards`). Every failed channel was searched manually on `2026-12-13`, and expanded GitHub inspection on `2026-12-13` identified and fetched `MColbrook/AIM` Problem 142 / PR #170 verbatim. Live web/registry checks performed on `2026-12-13` are not offline-reproducible from this archive.

---

## 1. Verbatim Inspection of Parent OpenAI Preprints, Lean 4 Sources, and AIM Problem 142

1. **OpenAI (`openai/math`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, read verbatim):**
   - **Preprint 1 (September 25, 2026):** *Ergodicity of triangular billiards with an irrational angle* (`preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026/build/source/main.tex`, 825 lines). Proves ergodicity for nondegenerate Euclidean triangles ($N = 3$) with at least one angle irrational relative to $\pi$ (Theorem 1).
   - **Preprint 2 (October 5, 2026):** *Weak mixing of triangular billiards with an irrational angle* (`preprints/Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026/build/sections/{introduction,geometry,energy,rigidity,conclusion}.tex`, 895 lines; 13-page PDF `weak-mixing-triangular-billiards.pdf`). Proves weak mixing for nondegenerate Euclidean triangles ($N = 3$) with at least one angle irrational relative to $\pi$ (Theorem 1.1, p. 1; Proposition 2.1, pp. 4 & 8--11; Lemmas 3.1--3.3, pp. 5--7; Proposition 5.1 & Eq. (28), pp. 11--12; Lemma 5.2, p. 12; paper only, not formalized in Lean 4).
   - **Lean 4 formalization:** `lean/OAI/Dynamics/TriangleBilliards/` (39 `.lean` files, 12,363 lines, `0 sorry`, `0 axiom`, `0 admit`), `lean/ComparatorChallenges/IrrationalTriangleBilliard.lean`, and `lean/docs/150.md`. Formalizes ergodicity of triangles (`Fin 3`) only. Neither OpenAI preprint nor the Lean 4 codebase proves or claims ergodicity or weak mixing for $N \ge 4$ polygons, non-convex polygons, polygonal domains with holes or slits, or closed flat cone surfaces.

2. **AIM Problem Catalogue (`github.com/MColbrook/AIM`, Problem 142 / PR #170, October 15, 2026, read verbatim):**
   - `https://github.com/MColbrook/AIM/blob/main/problems/142-irrational-nonergodic-polygon.md` (closed as answered October 15, 2026 via PR #170, `https://github.com/MColbrook/AIM/pull/170`, merged `2026-10-15T21:46:51Z`).
   - Companion AI review: `https://github.com/MColbrook/AIM/blob/main/research/solution_reviews/2026-10-15-active-prs/142-independent-zero-frequency-review.md` (*AIM142: independent zero-frequency proof audit*).
   - **What it claims and proves:** Claims **zero-frequency ($\lambda = 0$) ergodicity** for every simple irrational polygon (including non-convex reflex vertices), thereby recording a negative answer to Gutkin's Open Problem 8 by rebuilding the unrefereed OpenAI October 5, 2026 argument at $\lambda = 0$ on the flat double of a simple polygon and applying adjacent-side reflection rotation.
   - **Explicit exclusions stated verbatim in the companion review:** *"The stronger nonzero-frequency weak-mixing conclusion is unnecessary and is not certified here. No human or Lean verification is claimed."* It does **not** prove or claim nonzero-frequency rigidity ($\lambda \neq 0$) or weak mixing beyond triangles, nor ergodicity/weak mixing for multiply-connected polygonal domains (with holes or slits), nor abstract closed oriented flat cone surfaces, nor the Symmetric Lozenge Dual-Kernel of Appendix A.

---

## 2. Literature and Preprint Baseline (Verified 2026-12-13)

| Author(s) & Reference | Date | Identifier / URL | What It Proves / States | Relationship to This Work |
|---|---|---|---|---|
| **A. N. Zemlyakov & A. B. Katok**, *"Topological transitivity of billiards in polygons"*, *Math. Notes* **18**(2), 760--764 | 1975 | `doi:10.1007/BF01818045` | Unfolding of polygonal billiards to flat surfaces; null vertex-hit exception; topological transitivity for generic polygons. | Foundational unfolding construction. |
| **S. Kerckhoff, H. Masur, & J. Smillie**, *"Ergodicity of billiard flows and quadratic differentials"*, *Ann. of Math.* (2) **124**(2), 293--311 | 1986 | `doi:10.2307/1971280` | Unique ergodicity in a.e. direction for rational polygons; ergodicity of the full flow for a dense $G_\delta$ set of polygons. | Classical generic baseline. |
| **A. Katok**, *"The growth rate for the number of singular and periodic orbits for a polygonal billiard"*, *Comm. Math. Phys.* **111**(1), 151--160 | 1987 | `doi:10.1007/BF01239021` | Subexponential growth of generalized diagonals in polygonal billiards. | Distinct from Katok (2004) Problem 3 ergodicity question; cited to prevent conflation. |
| **Ya. B. Vorobets**, *"Ergodicity of billiards in polygons"*, *Sb. Math.* **188**(3), 389--434 | 1997 | `doi:10.1070/SM1997v188n03ABEH000211` | Explicit superexponential rational-approximation sufficient condition for ergodicity. | Classical rational-approximation baseline. |
| **H. Masur & S. Tabachnikov**, *"Rational billiards and flat structures"*, *Handbook of Dynamical Systems* **1A**, 1015--1089 | 2002 | `doi:10.1016/S1874-575X(02)80015-7` | Survey of rational billiards, unfolding, and flat cone surfaces. | Reference survey. |
| **A. Katok**, *"Five Most Resistant Problems in Dynamics"*, CMI / MSRI Conference on Recent Progress in Dynamics | Sep 27, 2004 | https://www.slmath.org/workshops/267/schedules/1789 | Problem 3 poses three questions for general polygons: (1) orbit growth rate, (2) existence of periodic orbits, (3) ergodicity. | Problem source; our Corollary 2 addresses part (3) only (upgraded to weak mixing; not orbit growth). |
| **E. Gutkin**, *"Billiard dynamics: An updated survey with the emphasis on open problems"*, *Chaos* **22**(2), 026116 | 2012 | `doi:10.1063/1.4729307`, `arXiv:1301.2547v1` | Section 4, Problem 8: *"Give an example of an irrational but nonergodic polygon."* (Read verbatim from `arXiv:1301.2547v1`.) | Negative answer already claimed at $\lambda = 0$ in AIM 142 / PR #170 (Oct 15, 2026); upgraded here to weak mixing and multiply-connected domains. |
| **G. Forni & N. Moll**, *"Cohomological equation for geodesic flows on flat surfaces"* | Oct 20, 2025 | `arXiv:2510.18128v1` | Angular Cauchy--Riemann bundle framework on compact flat cone surfaces; Section 3, Theorem 4.1, Corollary 4.2 prove constancy of $H^{1,0}$ Sobolev geodesic-invariant functions under non-rational holonomy. (Read verbatim from `arXiv:2510.18128v1`.) | Foundational analytic framework; assumes $H^{1,0}$ regularity (does not cover $L^\infty$ invariants). |
| **J. Chaika & G. Forni**, *"Weakly mixing polygonal billiards"*, *Ann. of Math.* (2) **203**(3), 695--735 | May 2026 | `doi:10.4007/annals.2026.203.3.1`, `arXiv:2003.00890` | Weak mixing of the full billiard flow for a dense $G_\delta$ set of $n$-gons ($n \ge 3$). | Generic $G_\delta$ baseline. |
| **G. Forni**, *"Existence of a Periodic Orbit for Billiards in Polygons"* | Jun 2026 | `arXiv:2606.10102` | Proves every finite bounded polygon (and closed flat cone surface) admits a regular periodic orbit. | Orthogonal (part (2) of Katok Problem 3, not ergodicity or weak mixing). |
| **OpenAI**, *"Ergodicity of triangular billiards with an irrational angle"* & *"Weak mixing of triangular billiards with an irrational angle"* | Sep 25 & Oct 5, 2026 | `openai/math` commit `0a7d702ba` | Ergodicity (Sep 25, with Lean 4) and weak mixing (Oct 5, paper only) for every nondegenerate triangle ($N = 3$) with an irrational angle. | Direct parent analytic framework; strictly $N = 3$. |
| **AIM Problem 142 / PR #170** (`MColbrook/AIM`) | Oct 15, 2026 | https://github.com/MColbrook/AIM/pull/170 | Zero-frequency ($\lambda = 0$) ergodicity of all simple irrational polygons (negative answer to Gutkin Open Problem 8), explicitly excluding $\lambda \neq 0$ weak mixing, holes/slits, and abstract cone surfaces. (Read verbatim.) | Prior public claim for $\lambda = 0$ simple-polygon ergodicity; our work adds $\lambda \neq 0$ weak mixing beyond triangles, holes/slits, abstract flat cone surfaces, and Appendix A. |

---

## 3. Recent 2026 Preprints and Registries Checked (2026-12-13)

- **arXiv (`math.DS`, Sep--Dec 2026):**
  - Fan & Hasselblatt, `arXiv:2610.26441` and `arXiv:2610.28247` (Oct 2026): strictly convex smooth / curved billiards (hyperbolic cone fields), not polygonal billiards.
  - No Sep--Dec 2026 arXiv preprint found proving weak mixing beyond triangles or ergodicity/weak mixing for multiply-connected polygonal domains or closed flat cone surfaces.
- **Zenodo:**
  - Degli Esposti (Oct 24, 2026): numerical code/data for parabolic triangle map (Casati--Prosen map), unrelated.
  - No competing Zenodo record found.
- **Hexagon (`hexagonmath.org`):**
  - Yi-Hsien Lai (Nov 2026, *Exact results for self-avoiding billiards*): unrelated.
  - Boorstein (Nov & Dec 2026): rational polygons / perpendicular trajectories only.
- **Palomar (`palomar-registry.org`):**
  - `PALOMAR-2026-12-03-000030` (Genin--Khesin--Tabachnikov Lorentz null-billiard rigidity): unrelated.
- **GitHub (`openai/math`, `MColbrook/AIM`, `oai-math-revised`, `formal-conjectures`, `argus-mathematics`, `Foundation-0`):**
  - `MColbrook/AIM` Problem 142 / PR #170 (Oct 15, 2026): **found and documented verbatim above** ($\lambda = 0$ ergodicity for simple irrational polygons only; explicitly does not certify weak mixing $\lambda \neq 0$, multiply-connected domains with holes/slits, or abstract closed flat cone surfaces).
  - `oai-math-revised` tracks OpenAI's triangle billiard paper ($N = 3$) only; no weak-mixing, multiply-connected, or flat-cone-surface extension or PR found.

---

## 4. Prior-Work Conclusion (2026-12-13)

Zero-frequency ($\lambda = 0$) ergodicity of all simple irrational polygons (and the resulting negative answer to Gutkin's Open Problem 8) was already publicly claimed on October 15, 2026 in AIM Problem 142 / PR #170 (`github.com/MColbrook/AIM`), adapting OpenAI's unrefereed October 5, 2026 triangle preprint. Across arXiv, OpenAlex, Zenodo, GitHub (including `openai/math` and `MColbrook/AIM`), Hexagon, Palomar, and the web as of `2026-12-13`, we found no prior proof of weak mixing ($\lambda \neq 0$) beyond triangles (Corollary 2(2)), nor of ergodicity or weak mixing for multiply-connected polygonal domains with holes or slits (Corollary 2(1)) or abstract closed connected oriented flat cone surfaces with infinite rotational holonomy (Theorem 1), nor of the standalone Symmetric Lozenge Dual-Kernel of Appendix A (Theorem 12); this is not a claim of priority.
