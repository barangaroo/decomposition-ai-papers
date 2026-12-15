# Existence of Effective Bombieri--Lang Algorithms off Known Exceptional Loci and Automatic Effective Finiteness Without Knowing $E(X)$, Conditional on OpenAI's Effective Truncated Vojta Theorem at Commit 0a7d702ba75d (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25179383. Preprint, not peer reviewed.

## What this archive contains

In *Vojta's conjecture and strong Bombieri--Lang* (OpenAI, December 11, 2026, `github.com/openai/math`, commit `0a7d702ba75d`), Theorem A (`lean/ComparatorChallenges/EffectiveVojta.lean`, `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`) asserts the existence of a partial recursive algorithm computing a proper closed exceptional set $Z \subsetneq X$ and constant $C \in \mathbb{Z}_{>0}$ for Vojta's truncated height inequality on any smooth proper integral variety $X/K$, while Theorems B and C deduce non-effective bounded-degree height bounds and strong Bombieri--Lang finiteness off Lang's geometric exceptional locus $E(X, D)$. OpenAI explicitly notes immediately after Theorem C (`build/main.tex`) that their arguments for Theorems B and C yield neither an algorithm to compute $E(X, D)$ nor effective finiteness on its complement.

Because Hypothesis **(EV)** (`solve_correct`) is stated existentially ($\exists f,\; \mathrm{Partrec}\, f$), Theorems 1 and 2 establish the **existence** of total recursive algorithms (explicit relative to any implementation of the solver in Hypothesis **(EV)** for Theorem 1 and Theorem 2(1) in dimensions $1 \le n \le 4$, and pure existence per fixed dimension $n \ge 5$ in Theorem 2(2) where Hacon--McKernan/Takayama thresholds $r_m$ are not tabulated). This preprint is independent of and complementary to the overlapping December 13, 2026 orbifold preprint of Wu and Peng (doi:10.5281/zenodo.25154105) and Henriksson's December 2, 2026 preprint (doi:10.5281/zenodo.24754303), making no claim of priority. Specifically, it proves:

1. **Unconditional infrastructure (Lemmas 1--5):** Algorithmic constant-tracking version of classical Weil height positivity off the base locus (Hindry--Silverman, Theorem B.3.2(e); Lemma 1); classical compositum root-discriminant subadditivity $d(FL) \le d(F) + d(L)$ without linear disjointness, base-change monotonicity of truncated counting functions, and Nullstellensatz-cleared birational contact transfer for `Homogeneous` contact and `ModelContact` including scheme-theoretic spreading-out of a supplied proper model (Lemma 2); Galois-intersection dimension drop for reduced $K$-irreducible non-geometrically-irreducible subschemes (Lemma 3); algorithmic decidability of general type via birational invariance of pluricanonical systems and bounded pluricanonical birationality thresholds $r_1 = 3$, $r_2 = 5$ (Bombieri, 1973), $r_3 = 61$ (Chen--Chen, 2015, arXiv:1302.0374v4, Theorem 1.6), and Hacon--McKernan (arXiv:math/0504327v3, Theorem 1.1) / Takayama (2006) for $m \ge 4$ (Lemma 4); and computable encoding into `EffectiveVojta.Solvers.Problem.Encoded` (Lemma 5, proving isomorphism-uniqueness of `IsLogCanonicalBundle` from OpenAI's external Lean definitions to eliminate `Classical.epsilon` and verifying `Generator.Realizes` on explicit Jacobian-minor/Cartier local trivializations with explicit pole-order degree bounds).
2. **Effective Bombieri--Lang and effective Theorem B off any given $E_0 \supseteq E(X, D)$ (Theorem 1, conditional on (EV)):** For any smooth projective geometrically integral log-general-type pair $(X, D)$ over a number field $K$, explicit proper model (or homogeneous equations $B_D$), and closed $K$-subscheme $E_0 \supseteq E(X, D)$ ($D \subseteq E_0$), total recursive algorithms exist (explicit relative to a solver for (EV)) that compute rational $(c_{\mathrm{eff}}, C_{\mathrm{eff}})$ for bounded-degree Vojta off $E_0$, list exact $(X \setminus E_0)(K)$ and bounded-discriminant points of degree $\le r$ when $D = \emptyset$, and list all $S$-integral points off $E_0$ when $D \neq \emptyset$.
3. **Automatic effective finiteness without knowing $E(X)$ (Theorem 2 and Corollaries 3a--3c, conditional on (EV)):** Taking only $(K, X)$ with zero prior description of $E(X)$, there exists a total recursive algorithm for dimensions $1 \le n \le 4$ (explicit relative to a solver for (EV); using only elementary curve normalization for $n = 2$), and for each fixed dimension $n \ge 5$ there exists a total recursive algorithm (existence only), that halts and outputs $(E_{\mathrm{found}} \subseteq E(X), H_{\max} \in \mathbb{Q}_{>0}, \Sigma \subset X(K))$ satisfying the exact set equality $X(K) \setminus E_{\mathrm{found}}(K) = \Sigma$ (hence $(X \setminus E(X))(K) \subseteq \Sigma$ and $h_H(x) \le H_{\max}$ on $(X \setminus E(X))(K)$). Corollaries 3a--3c specialize to Effective Mordell and Effective Siegel, number-field classes with $E(X) = \emptyset$, and reduction of $(X \setminus E(X))(K)$ to finite membership testing on $\Sigma$.
4. **Unconditional worked smooth quintic surfaces and exact verification (Theorem 4 and Computational result 5):** Explicit integer Nullstellensatz smoothness certificates for $S_5 : x_0^3 x_2^2 - x_1^5 + x_3(x_0^4 + x_2^4 + x_3^4) = 0 \subset \mathbb{P}^3_{\mathbb{Q}}$ proving that the exact set of primes of singular reduction for this integral projective model in $\mathbb{P}^3_{\mathbb{Z}}$ is $\{2, 5, 7, 13\}$ ($\mathbb{F}_{49} \times \mathbb{F}_{49}$ at $p = 7$, $\mathbb{F}_{13^4}$ at $p = 13$), mutual birational inverses between $\mathbb{P}^1$ and $C_0 = S_5 \cap \{x_3 = 0\}$ ($p_a(C_0) = 6$ vs. $g(\widetilde{C}_0) = 0$), $5$-Eisenstein Galois descent on the Fermat quintic $F_5 \cap \{x_0 + x_1 = 0\}$, and exact Northcott partitions up to $H_{\mathrm{mult}} \le 10$ ($F_5$: 381 points, all on the $3$ $\mathbb{Q}$-lines; $S_5$: 9 points, $4$ on $C_0$ and 5 outside).

| Path | Content |
|---|---|
| `paper/` | The preprint: Markdown source (`effective-bombieri-lang-automatic.md`) and compiled PDF (`effective-bombieri-lang-automatic.pdf`). |
| `verify/verify.py` | Main exact integer/rational verifier (pure Python 3.9+ stdlib, zero floats, `-B -I` compatible, refuses `-O`): checks V1 (29 Fermat + 4 $S_5$ Nullstellensatz smoothness certificates and adjunction), V2 (269 plurigenus and Kodaira-contrast checks), V3 ($5$-Eisenstein Galois descent on $F_5$, $C_0$ birational inverses $p_a = 6 \to g = 0$, nodal cubic), V4 (1,239 height-positivity points including sharp $C_{\mathrm{mult}} = \max\mathrm{ratio} = 7$ and tight per-point rejection of $C_{\mathrm{mult}} - 10^{-3}$), V5 (24 compositum discriminant pairs including $\mathcal{O}_{\mathbb{Q}(\sqrt[3]{2}, \zeta_3)}$ of discriminant -34,992, 139 $(e, f)$ signatures, 275 `Homogeneous.hit` checks including Nullstellensatz clearing prime $p = 7$), and V6 (Northcott enumerations and bounded-height surface descent driver on $F_5$ and $S_5$). |
| `verify/stress.py` | Independent stress and mutation suite (pure Python 3.9+ stdlib, zero floats, `-B -I` compatible, refuses `-O`): R1 brute-force $\mathbb{P}^3(\mathbb{F}_p)$ smoothness scan for $p \in \{3, 11, 17\}$ plus explicit singular points over $\mathbb{F}_2, \mathbb{F}_5, \mathbb{F}_7[u]/(2u^4-3), \mathbb{F}_{13}[u]/(2u^4-3)$; R2 70 independent monomial-basis plurigenus checks; R3 independent $\mathbb{P}^1$ parametrization vs. Northcott check on $C_0(\mathbb{Q})$ ($H \le 32$); R4 prime-by-prime $p$-adic $C_{\mathrm{mult}}$ and $4 \times 4$ trace-determinant check $\operatorname{disc}(\mathbb{Z}[\zeta_8]) = 256$; 4 boundary/excluded cases (B1--B4); 15 live non-tautological mutations (M01--M15); `-O` refusal on both scripts; and AST zero-float audit of both scripts. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log covering arXiv, OpenAlex, Zenodo, GitHub, and web (external online queries run on 2026-12-14; not offline-reproducible). |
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
V1 smoothness & adjunction: {'fermat_charts_certified': 29, 's5_charts_certified': 4}
V2 plurigenera & Kodaira: {'plurigenus_identities_verified': 269}
V3 curve normalization & Galois descent: {'q_lines_on_f5': 3, 'c0_pa': 6, 'c0_geometric_genus': 0, 'birational_identities_verified': 6}
V4 height positivity: {'height_points_verified': 1239, 'c_mult_case2': 10, 'c_mult_case3': 6, 'c_mult_case4_sharp': 7, 'max_ratio_case4': 7, 'tight_rejection_verified': 1}
V5 discriminant & contact bounds: {'disc_pairs_verified': 24, 'ef_signatures_verified': 139, 'homog_contact_checks': 275, 'disc_s3': -34992}
V6 Northcott & surface descent driver: {'c5_pts_h20': 3, 'qi_quartic_sols': 16, 'f5_pts_h10': 381, 'f5_sigma_h10': 0, 's5_pts_h10': 9, 's5_sigma_h10': 5}
verified Theorem 4: S_5 model smoothness certs (4 charts, singular primes {2,5,7,13}), C_0 birational inverses (p_a=6 -> g=0), F_5 5-Eisenstein Galois descent (3 Q-lines), and H<=10 Northcott counts (F_5: 381 pts, Sigma=0; S_5: 9 pts, Sigma=5)
verified Computational result 5: exact zero-float verification V1-V6 completed with 0 failures (29 Fermat + 4 S_5 charts, 269 plurigenus checks, 1239 height points with sharp C_mult=7 and tight rejection, 24 disc pairs, 139 (e,f) signatures, 275 Homogeneous.hit checks)
```

Expected output from `stress.py`:

```text
R1 sharp S_5 bad-prime scan: {'smooth_fp_scanned': [3, 11, 17], 'sharp_bad_primes': [2, 5, 7, 13]}
R2 independent monomial-basis plurigenera checks: 70
R3 C_0 parametrization vs Northcott (H<=32 pts): 8
R4 independent p-adic C_mult & Z[zeta_8] disc: {'mats_checked': 3, 'disc_z8': 256}
Boundary & excluded cases verified: 4/4
Live mutations rejected: 15/15
Optimization refusal & AST zero-float audit: {'opt_refusals': 2, 'ast_zero_float_files': 2}
verified stress suite: 4 independent recomputations, 4/4 boundary cases, 15/15 live mutations rejected, 2/2 -O refusals, 2/2 AST zero-float files, 0 failures
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`; runtimes vary by hardware): `verify.py` 0.13 s (Python 3.12.13) / 0.47 s (Python 3.9.6); `stress.py` 0.13 s (Python 3.12.13) / 0.40 s (Python 3.9.6).

## What the programs do and do not check

All mathematical computations in `verify/` use exact arbitrary-precision integer and `fractions.Fraction` arithmetic with zero floating-point operations (audited by AST scan in `stress.py`). Every summary line is printed only after assertions succeed, both scripts run cleanly under `python3 -B -I` (tested under Python 3.12.13 and macOS Python 3.9.6) and refuse `python3 -O`, `verify.py` enforces tight per-point rejection strictly below sharp $C_{\mathrm{mult}} = 7$, and all 15 live mutations in `stress.py` are asserted to fail. The scripts verify Theorem 4 and the concrete algebraic, arithmetic, and finite-height descent instances of Lemmas 1--4 listed in Computational result 5. They do **not** execute OpenAI's non-primitive-recursive proof-search algorithm `EffectiveVojta.Solvers.solve_correct`, do **not** formalize Lemmas 1--5, Theorems 1--2, or Corollaries 3a--3c in Lean 4, and do **not** prove Hypothesis **(EV)**.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
