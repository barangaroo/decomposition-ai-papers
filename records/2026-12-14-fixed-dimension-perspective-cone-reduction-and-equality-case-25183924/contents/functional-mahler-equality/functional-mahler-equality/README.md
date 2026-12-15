# Fixed-Dimension Perspective-Cone Reduction and Equality Cases of the General Functional Mahler Inequality

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25183924. Preprint, not peer reviewed.

## What this archive contains

This archive accompanies a preprint whose proofs are complete on paper (not computer-assisted), establishing a fixed-dimension ($n+1 \Rightarrow n$) geometric-to-functional Mahler reduction and the complete equality-case classification of the general ($e^n$) functional Mahler inequality:

- **Theorem 1 (Fixed-dimension reduction):** For every integer $n \ge 1$, the general geometric Mahler inequality $P(K) \ge (n+2)^{n+2}/((n+1)!)^2$ in $\mathbb{R}^{n+1}$ implies $M(\varphi) \ge \mathcal{P}(\varphi) \ge e^n$ for every proper lower-semicontinuous convex function $\varphi : \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ with $0 < \int_{\mathbb{R}^n} e^{-\varphi} < \infty$; and simplex equality rigidity in $\mathbb{R}^{n+1}$ implies $M(\varphi) = e^n \iff \varphi(x) = \varphi_0(Bx) + d$ ($B \in \mathrm{GL}_n(\mathbb{R})$, $d \in \mathbb{R}$) and $\mathcal{P}(\varphi) = e^n \iff \varphi(x) = \varphi_0(Bx + a) + d$ ($B \in \mathrm{GL}_n(\mathbb{R})$, $a \in \mathbb{R}^n$, $d \in \mathbb{R}$), where $\varphi_0(x) = \sum_{i=1}^n x_i + \iota_{[-1,\infty)^n}(x)$.
- **Corollary 3 (All dimensions):** Combined with Theorem 1.1 of OpenAI (September 22, 2026), gives the complete equality classification of $M(\varphi) = e^n$ and $\mathcal{P}(\varphi) = e^n$ for every $n \ge 1$.
- **Corollary 4 (Low dimensions independently of OpenAI 2026):** For $n=1$ via Mahler (1938) and Meyer (1991), recovering the known one-dimensional inequality and equality classification of Fradelizi--Meyer (2008, 2010), and for $n=2$ via the three-dimensional geometric theorem of Chen--Li--Xi--Xu (`arXiv:2605.09334v3`).
- **Corollary 5 (Without lower semicontinuity):** Extends the inequality and equality classification to arbitrary convex functions up to $\partial\operatorname{dom}\varphi$.

| Path | Content |
|---|---|
| `paper/` | Preprint LaTeX source (`functional-mahler-equality.tex`) and compiled PDF (`functional-mahler-equality.pdf`). |
| `verify/verify.py` | Independent companion verifier (pure Python 3.9+ stdlib, `-B -I` compatible, refuses `-O`): checks exact rational extremizer perspective-cone dual-basis identities and projective slice simplices for $n = 1, \dots, 10$, 6 affine-transformed extremizer cases ($n = 1, 2, 3$), 5 exact 2D polygon polar-volume recomputations (including the 4-vertex trapezoid slice of $(|x|-1)_+$), the exact 3D non-simplicial square-pyramid cone ($M/e^3 = 32/27$), and high-precision composite Gauss--Legendre quadrature checks of the 3-step inequality chain across 19 convex functions in $n = 1, \dots, 4$ (using hand-derived closed forms / 1D quadrature formulas for $\log I, \log J, p, q$). |
| `verify/stress.py` | Independent adversarial stress suite (pure Python 3.9+ stdlib, `-B -I` compatible, refuses `-O`): exact Gram-determinant volume recomputations ($n=1,\dots,6$), simplex-norm degree counts ($n=1,\dots,6$), genuinely independent non-polyhedral geometric slice-identity recomputation from $\varphi$ and $\varphi^*$ directly (for $e^x - x$ and $\frac{1}{2}x^2+x+\iota_{[-1,\infty)}(x)$), formula evaluations on shifted-extremizer Santaló minimization / shift divergence / regular $k$-gonal cones, explicit non-convex bump counterexample ($M(\varphi) < e$), small smooth perturbations, 7/7 live mutations passed directly into `verify.py` checkers, and subprocess `-O` refusal on both scripts. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log (external online queries run on 2026-12-14; not offline-reproducible). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (code in `verify/`) and CC BY 4.0 (original text and logs). |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Expected output from `verify.py`:

```text
[1] Exact rational extremizer cone & slice simplex verified for n = 1..10
[2] Exact rational affine-extremizer & barycenter checks verified (6 cases)
[3] Exact rational 2D polygon polar-volume recomputations verified (5 cases):
    - 1D extremizer (triangle): 3 verts, |K|=1/2, |K^o|=27/2, (4/27)|K||K^o|=1
    - 1D shifted extremizer a=-1/2 (triangle): 3 verts, |K|=1/8, |K^o|=54, (4/27)|K||K^o|=1
    - 1D |x| (triangle): 3 verts, |K|=1, |K^o|=27/4, (4/27)|K||K^o|=1
    - 1D asymmetric V (non-centered triangle): 3 verts, |K|=3/4, |K^o|=81/8, (4/27)|K||K^o|=9/8
    - 1D (|x|-1)_+ (4-vertex trapezoid, exact rational): 4 verts, |K|=3/4, |K^o|=27/2, (4/27)|K||K^o|=3/2
[4] Exact rational 3D non-simplicial square-pyramid cone verified: M/e^3 = 32/27
[5] High-precision 3-step inequality chain verified (19 cases, n=1..4):
    - n=1 1D extremizer               : s=1.00000 | 1 <= 1.000000 <= 1.000000 <= 1.000000
    - n=1 1D extremizer + 10 (p=-9)   : s=1.00000 | 1 <= 1.000000 <= 1.000000 <= 1.000000
    - n=1 1D extremizer - 10 (q=-10)  : s=1.00000 | 1 <= 1.000000 <= 1.000000 <= 1.000000
    - n=1 1D shifted a=-0.5           : s=0.50000 | 1 <= 1.000000 <= 1.000000 <= 1.213061
    - n=1 1D shifted a=1.0            : s=2.00000 | 1 <= 1.000000 <= 1.000000 <= 1.359141
    - n=1 1D Gaussian x^2/2           : s=1.00000 | 1 <= 1.462164 <= 2.311455 <= 2.311455
    - n=1 1D Gaussian + 5 (p=-4.5)    : s=1.00000 | 1 <= 1.462164 <= 2.311455 <= 2.311455
    - n=1 1D |x|                      : s=1.00000 | 1 <= 1.000000 <= 1.471518 <= 1.471518
    - n=1 1D (|x|-1)_+                : s=1.08198 | 1 <= 1.179229 <= 1.854434 <= 1.860353
    - n=1 1D perturbed x + 0.05x^2    : s=1.20220 | 1 <= 1.175360 <= 1.360214 <= 1.384985
    - n=1 1D e^x - x                  : s=0.96993 | 1 <= 1.625575 <= 2.353273 <= 2.354359
    - n=2 2D extremizer               : s=2.00000 | 1 <= 1.000000 <= 1.000000 <= 1.000000
    - n=2 2D simplex norm h_Delta2    : s=2.00000 | 1 <= 1.000000 <= 1.827026 <= 1.827026
    - n=2 2D Euclidean norm |x|_2     : s=2.00000 | 1 <= 1.462164 <= 2.671411 <= 2.671411
    - n=3 3D extremizer               : s=3.00000 | 1 <= 1.000000 <= 1.000000 <= 1.000000
    - n=3 3D square-pyramid cone exp  : s=3.00000 | 1 <= 1.185185 <= 1.185185 <= 1.185185
    - n=3 3D Lorentz cone exp         : s=3.00000 | 1 <= 1.462164 <= 1.462164 <= 1.462164
    - n=4 4D extremizer               : s=4.00000 | 1 <= 1.000000 <= 1.000000 <= 1.000000
    - n=4 4D simplex norm h_Delta4    : s=4.00000 | 1 <= 1.000000 <= 2.384849 <= 2.384849
ALL VERIFICATION CHECKS SUCCEEDED in <t>s
```

Expected output from `stress.py`:

```text
[1] Independent recomputations (Gram volumes, degree counts) & shifted-extremizer Santaló check succeeded
[1D] Independent non-polyhedral geometric slice-identity checks (2 cases):
    - e^x - x               :  483-gon (4/27)|K||K^o|=1.625509 vs direct quadrature=1.625574
    - x^2/2 + x on [-1,inf) : 2821-gon (4/27)|K||K^o|=1.348751 vs direct quadrature=1.348760
[2] Boundary & excluded cases (non-convex counterexample, shift divergence, k-gons, local perturbations) succeeded
[3] Live mutation tests: 7/7 corruptions rejected:
    - REJECTED: M1: corrupted ray breaks V^T R = I
    - REJECTED: M2: wrong homogeneity exponent rejected
    - REJECTED: M3: shifted extremizer fails M = e^n
    - REJECTED: M4: dropped vertex from trapezoid rejected
    - REJECTED: M5: non-interior origin polygon rejected
    - REJECTED: M6: multi-facet epigraph fails degree-1 check
    - REJECTED: M7: corrupted Mahler constant rejected
[4] Python -O refusal verified for both verify.py and stress.py
ALL STRESS AND MUTATION CHECKS SUCCEEDED in <t>s
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`; runtimes vary by hardware): `verify.py` 0.47 s (Python 3.12.13) / 0.90 s (Python 3.9.6); `stress.py` 0.13 s (Python 3.12.13) / 0.22 s (Python 3.9.6).

## What the scripts do and do not check

The proofs of Theorem 1 and Corollaries 3--5 are complete on paper and do not rely on computation. The scripts in `verify/` provide independent exact rational checks (dual-basis identities, polynomial denominators, projective slice simplex and polygon polar volumes, and the 3D square-pyramid cone) and composite 16-point Gauss--Legendre numerical sanity checks of the 3-step inequality chain across tested families, together with boundary counterexamples and 7 live mutation tests. Every summary line prints only after all assertions succeed, and both scripts refuse `python3 -O`. They do not formally check the prose proofs in Section 3 or re-prove the geometric Mahler theorem in dimension $n+1$.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
