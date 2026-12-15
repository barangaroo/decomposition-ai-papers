# Prior-Work Sweep: Fixed-Dimension Perspective-Cone Reduction and Equality Cases of the General Functional Mahler Inequality

Date: 2026-12-14.
Note: External online queries below were executed on 2026-12-14 and are not offline-reproducible.

## Target statements

1. **Fixed-dimension reduction ($n+1 \Rightarrow n$):** For every integer $n \ge 1$, the general geometric Mahler inequality $P(K) \ge (n+2)^{n+2}/((n+1)!)^2$ for convex bodies $K \subset \mathbb{R}^{n+1}$ implies the general functional Mahler inequality $M(\varphi) \ge \mathcal{P}(\varphi) \ge e^n$ for every proper lower-semicontinuous convex function $\varphi:\mathbb{R}^n \to \mathbb{R}\cup\{+\infty\}$ with $0 < \int_{\mathbb{R}^n} e^{-\varphi} < \infty$; and simplex rigidity in dimension $n+1$ implies the complete equality characterization ($M(\varphi) = e^n \iff \varphi(x) = \varphi_0(Bx)+d$, $\mathcal{P}(\varphi) = e^n \iff \varphi(x) = \varphi_0(Bx+a)+d$, where $\varphi_0(x) = \sum_{i=1}^n x_i + \iota_{[-1,\infty)^n}(x)$).
2. **All-dimensional equality classification:** Combined with Theorem 1.1 of OpenAI (September 22, 2026), complete equality characterization of $M(\varphi) = e^n$ and $\mathcal{P}(\varphi) = e^n$ for all $n \ge 1$ (and for non-lsc convex functions up to $\partial\operatorname{dom}\varphi$).
3. **Planar case ($n=2$) independently of the all-dimensional geometric theorem:** Combined with the three-dimensional general Mahler theorem and tetrahedron rigidity of Chen--Li--Xi--Xu (`arXiv:2605.09334v3`), complete inequality and equality characterization in $\mathbb{R}^2$.

## Channels searched (2026-12-14)

### 1. arXiv (API and direct LaTeX source inspection)
- Queries: `"functional Mahler inequality equality"`, `"perspective cone Mahler log-concave"`, `"functional volume product equality simplex"`, `all:"functional Mahler"`, `all:"Mahler" AND all:"log-concave" AND all:"equality"`, `all:"perspective" AND all:"Mahler" AND all:"cone"`.
- Relevant hits read directly from arXiv LaTeX sources:
  - `arXiv:2605.09334v3` (S. Chen, Y. Li, D. Xi, Z.-F. Xu, *The Mahler Conjecture in Three Dimensions*, 2026): proves the 3D general geometric Mahler inequality and tetrahedron rigidity (`Main Result`, Section 1); does not treat functional Mahler or a fixed-dimension reduction.
  - `arXiv:2406.07406v1` (M. Fradelizi, F. Marín Sola, *Entropy, slicing problem and functional Mahler's conjecture*, 2024): studies local minimizers and functional slicing; does not prove a fixed-dimension reduction or global equality classification for general $\varphi$.
  - `arXiv:2109.00871v3` (M. Fradelizi, N. Gozlan, S. Zugmeyer, *Transport proofs of some functional inverse Santaló inequalities*, 2021; published in *High Dimensional Probability IX*, 2023, `doi:10.1007/978-3-031-26979-0_4`): gives transport proof for $n=1$ and unconditional $n$-dimensional even case; explicitly notes (Section 1) that the geometric-to-functional implication of Fradelizi--Meyer (2008) requires the geometric inequality in all dimensions.
  - `arXiv:2301.06131v1` (M. Fradelizi, M. Meyer, A. Zvavitch, *Volume product*, 2023): Section 5.2 (Conjecture 3 and Theorem 16) records that Conjecture 3 (including its equality case) holds for $n=1$ (Fradelizi--Meyer 2008, 2010) and for all $n \ge 1$ on affine images of coordinatewise non-decreasing functions on $\mathbb{R}_{\ge 0}^n$ (Fradelizi--Meyer 2008); Section 5.2 (Remark 11) records the converse one-extra-dimension implication (functional $n+1 \Rightarrow$ geometric $n$), whereas in the geometric-to-functional direction it records only the all-dimensional $m \to \infty$ limiting construction in $\mathbb{R}^{n+m}$.
  - `arXiv:2101.08065v2` (M. Fradelizi, E. Nakhle, *The functional form of Mahler's conjecture for even log-concave functions in dimension 2*, IMRN 2023(12), 10067--10097, `doi:10.1093/imrn/rnac120`): proves the separate **even** ($4^n$) functional Mahler conjecture and its equality cases in $n=2$.
  - `arXiv:1710.08084v2` (B. Klartag, *Isotropic constants and Mahler volumes*, Adv. Math. 330, 2018, 74--108, `doi:10.1016/j.aim.2018.03.009`): develops the cone-Laplace correspondence (`Lemma 2.1`, `Corollary 4.1`) for geometric convex bodies; does not apply it to perspective cones of log-concave functions for a fixed-dimension geometric-to-functional reduction.
- Result: No arXiv preprint found proving either the $n+1 \Rightarrow n$ reduction or the general ($e^n$) functional equality classification for $n \ge 2$.

### 2. OpenAlex and Crossref
- Automated OpenAlex API queries (`"functional Mahler inequality equality"`, `"perspective cone Mahler log-concave"`, `"functional volume product equality simplex"`, citers of `2605.09334`, and later works of its first author) returned HTTP 429 (rate-limited) on 2026-12-14.
- Manual follow-up via Crossref REST API (`"functional Mahler inequality equality"`, `"functional inverse Santalo equality"`, plus title lookups for Fradelizi--Nakhle 2023 and Fradelizi--Gozlan--Zugmeyer 2023) verified DOIs and publication details and found no competing theorem on the general functional Mahler equality classification or fixed-dimension perspective-cone reduction.

### 3. Zenodo (DataCite API and web search)
- Queried DataCite API (`client-id=cern.zenodo`) for `"functional Mahler"`, `Mahler AND "log-concave"`, `Mahler AND simplex AND equality`, `"functional Mahler inequality equality"`, `"perspective cone Mahler log-concave"`, `"functional volume product equality simplex"`.
- Hits: 0 relevant hits for `"functional Mahler"` and `Mahler AND "log-concave"`; `Mahler AND simplex AND equality` returned 2 unrelated records on Lagrangian products of polygons (`10.5281/zenodo.23604267`, `10.5281/zenodo.23604268`); broader queries returned only unrelated non-convex-geometry records.

### 4. GitHub
- Inspected `github.com/openai/math` (`preprints/The-Mahler-Conjecture-for-General-Convex-Bodies-September-22-2026`, commit `adc7f1241b42`, dated September 22, 2026):
  - `Theorem 1.1` proves the general geometric Mahler inequality and simplex equality classification in every dimension $d \ge 1$ (with a Lean 4 formalization).
  - `Corollary 1.2` deduces the functional Mahler inequality $M(\varphi) \ge e^n$ for all $n \ge 1$ via the all-dimensional $m \to \infty$ limiting implication of Fradelizi--Meyer (2008).
  - `Section 8.1` (`09-consequences.tex`, lines 46--49) explicitly states: *"The simplex equality classification in Theorem 1.1 does not by itself classify equality for functional Mahler: the limiting implication does not transfer equality cases [Fradelizi--Meyer 2008, p. 1437]."*
- Queried `github.com/google-deepmind/formal-conjectures` issues and pull requests (open and closed) for `"functional Mahler" OR "Mahler conjecture"` (14 hits, mostly Mahler's $3/2$-problem and an open PR `#6977` for the symmetric geometric Mahler inequality; no entry or PR proving the general functional Mahler equality classification or $n+1 \Rightarrow n$ reduction).

### 5. Web and ProofAtlas
- Searched web and ProofAtlas on 2026-12-14 for `"functional Mahler" equality cases`, `"perspective cone" Mahler`, and `"Mahler conjecture in dimension n+1" functional`.
- No prior proof found of either the fixed-dimension ($n+1 \Rightarrow n$) geometric-to-functional reduction or the equality classification of $M(\varphi) = e^n$ and $\mathcal{P}(\varphi) = e^n$ for $n \ge 2$.

## Strongest baselines and unread sources

- **Strongest prior inequality baselines:**
  - $n = 1$ (including equality) and coordinatewise non-decreasing functions on $\mathbb{R}_{\ge 0}^n$: Fradelizi--Meyer (2008, `doi:10.1016/j.aim.2008.03.013`; 2010, `doi:10.1007/s00605-008-0064-0`, as recorded in Fradelizi--Meyer--Zvavitch `arXiv:2301.06131v1`, Section 5.2, Theorem 16) and Fradelizi--Gozlan--Zugmeyer (`arXiv:2109.00871v3`, `doi:10.1007/978-3-031-26979-0_4`).
  - All $n \ge 1$: OpenAI (September 22, 2026, `Corollary 1.2`), via the all-dimensional $m \to \infty$ limiting reduction of Fradelizi--Meyer (2008).
- **Strongest prior geometric inputs used here:**
  - $d = 2$: Mahler (1938) and Meyer (1991, `doi:10.1007/BF01351770`).
  - $d = 3$: Chen--Li--Xi--Xu (`arXiv:2605.09334v3`, June 2026, unrefereed preprint).
  - All $d \ge 1$: OpenAI (September 22, 2026, `Theorem 1.1`, unrefereed preprint with Lean 4 formalization).
- **Unread primary sources (disclosed in paper Section 5):** Mahler (1938), Santaló (1949), Leindler (1972), Prékopa (1973), Meyer (1991), Gardner (2002), Fradelizi--Meyer (2008, 2010); historical attributions follow OpenAI (2026), Chen--Li--Xi--Xu (`arXiv:2605.09334v3`), Fradelizi--Gozlan--Zugmeyer (`arXiv:2109.00871v3`), and Fradelizi--Meyer--Zvavitch (`arXiv:2301.06131v1`), whose LaTeX sources were read directly.

This search is not a claim of priority.
