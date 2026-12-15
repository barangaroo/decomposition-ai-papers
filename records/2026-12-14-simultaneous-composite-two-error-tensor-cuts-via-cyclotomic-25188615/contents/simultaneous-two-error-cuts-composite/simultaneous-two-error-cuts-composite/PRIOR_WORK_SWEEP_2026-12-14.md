# Prior-Work Sweep: Simultaneous Composite Two-Error Tensor Cuts & Beyond-Flattening Tensor/Slice Rank

- **Date:** 2026-12-14
- **Topic:** Simultaneous multi-cut saturation for composite denominators in the two-error tensor approximation model ($Y = Z + G + E$, $2^b Z$ integral, $G \in 2^q \mathbb{Z}$, $\|E\|_F \le \epsilon \|Y\|_F$), cyclotomic companion-matrix factorization of integral band operators, and beyond-flattening ordinary CP tensor rank and two-mode slice rank bounds on $Y_n = \sum_{i=0}^{n-1} e_i^{\otimes h}$.

## Channels Searched (2026-12-14)

1. **arXiv** (`math.CO`, `math.NT`, `math.RA`, `cs.CC`, `cs.IT`): queried `"two-error"`, `"arithmetic tensor geometry"`, `"simultaneous cut rank"`, `"2-adic" AND "tensor rank"`, `"slice rank" AND "2-adic"`, `"companion matrix factorization"`, `"totally unimodular" AND "cyclic"`.
2. **OpenAlex**: queried work titles, abstracts, and citation graphs for `"arithmetic tensor geometry"`, `"two-error"` + `"tensor"`, and citing works of Anguas--Dopico--Hollister--Mackey (2023, `doi:10.1016/j.laa.2023.01.023`).
3. **Zenodo REST API** (`https://zenodo.org/api/records`): queried `"two-error"`, `"arithmetic tensor geometry"`, `"cut rank"`, `"flattening rank"`, `"tensor"`, `"Walsh-Hadamard"`, and read full metadata/records of `doi:10.5281/zenodo.25135691` and `doi:10.5281/zenodo.25145386`.
4. **GitHub**: inspected `openai/math` (commit `0a7d702`, *Arithmetic tensor geometry*, December 11, 2026 edition, PDF p. 6, Theorem 2.1), `Foundation-0/math0` (PR #91, `dec12_engines/tensor/README.md` read verbatim, plus PRs #91--#106), `Foundation-0/ground0` (PR #42, `theorems/robust-cut-rank-modular-wrap/README.md` read verbatim, plus PRs #33--#47), and `google-deepmind/formal-conjectures` issues/PRs.
5. **Non-arXiv preprint & formal-proof registries**:
   - **Hexagon** (`hexagonmath.org`): queried `"arithmetic tensor"`, `"two-error"`, `"simultaneous"`, `"cut rank"`, `"error rank"`. Five December 12--13, 2026 preprints referenced *Arithmetic tensor geometry* (`2612.01637v1`, `2612.01760v1` expository guides; `2612.01599v1`, `2612.01650v1`, `2612.01733v1` approximate stabilizer rank lower bounds) and `2612.01744v1` (stabilizer tensor spectra); zero hits for two-error simultaneous cuts or CP/slice rank on $Y_n$.
   - **Anonymath** (`anonymath.ai`): zero hits on `"two-error"`, `"simultaneous cut"`, or `"arithmetic tensor geometry"`.
   - **Palomar** (`palomar-registry.org`, live API revision `2675`, 2,723 verified Lean entries): zero hits on two-error tensor cuts or CP-rank-1 rigidity.

## Closest Prior and Parallel Works Identified (Read in Primary Sources)

1. **OpenAI (`[OAI]`):** *Arithmetic tensor geometry*, December 11, 2026 edition, GitHub repository `https://github.com/openai/math` (commit `0a7d702`, Theorem 2.1, p. 6; unrefereed preprint).
   - Introduces the two-error approximation model $Y = Z + G + E$ and proves the general-$\epsilon$ ($0 \le \epsilon < 1$) single-cut flattening rank lower bound $\operatorname{rank}(Z_A) \ge (1 - \epsilon^2) n_A (q - \log_2(1 + \epsilon/\sqrt{1-\epsilon^2}))/(b+q)$ (citing Zhou, Lemma 2.26, unread here, for the $J \otimes I$ flattening structure). Does not study tightness, simultaneous multi-cut attainment, composite denominators, CP tensor rank, or two-mode slice rank.
2. **A. R. Pullagurla (`[P26a]`):** *The minimum flattening rank under a small error and a 2-adically divisible error: exact values in an error window, the limiting law, and simultaneous attainment across cuts*, Zenodo preprint, December 13, 2026, `doi:10.5281/zenodo.25135691`.
   - Proves exact single-cut rank $\lceil nq/(b+q)\rceil$ in $(4^d-1)^{-1/2} \le \epsilon < \min\{n^{-1/2}, 2^{d/n}-1\}$ (Theorem 1), the limiting law via [OAI, Theorem 2.1] (Theorem 2), necessity of $p \mid R_{\mathcal{F}}$ and sufficiency for prime $p$, $p = 2^k$, $a \in \{1, p-1\}$, and $p \le 13$ (using computer-searched arrays at $p \in \{9, 10\}$; Theorems 4--5), single-label saturation rigidity (Theorem 6), and the three-cut Pareto frontier at $Y_4, b=q=18, \epsilon=1/32$ (Proposition 7).
   - Explicitly leaves open general composite denominators beyond $p \le 13$ and ordinary tensor (CP) rank.
3. **L. M. Anguas, F. M. Dopico, R. M. Hollister, and D. S. Mackey (`[ADHM23]`):** *Quasi-triangularization of matrix polynomials over arbitrary fields*, Linear Algebra and its Applications 665 (2023), 61--106, `doi:10.1016/j.laa.2023.01.023` (Theorem 3.1 cited as in [P26a]; full journal text not reread here).
   - Provides rational quasi-triangularization of matrix polynomials over arbitrary fields; does not construct $\mathbb{Z}$-integral band matrices in $\mathcal{R}_s(N)$ or $\{-1,0,1\}$ TU witnesses with partial-transpose invariance.
4. **Foundation-0 (`[F0-math0]`):** *Dyadic two-error tensor cut engine* (`dec12_engines/tensor/README.md`, read verbatim), GitHub PR #91, December 12, 2026 (`https://github.com/Foundation-0/math0/pull/91`).
   - Provides a C11/Python single-cut dyadic oracle and diagonal-block witnesses $A_{ij} = 2^{q(i-j)}$ matching $\lceil nq/(b+q) \rceil$ at $r = 32, q = 4, \epsilon = 1/16$ for $b \in \{0, 4, 8, 12, 16\}$ (noting a gap at $b = 6$). Does not treat simultaneous multi-cut attainment, composite denominators, or CP/slice rank.
5. **Foundation-0 (`[F0-ground0]`):** *Robust cut rank modular-wrap verification* (`theorems/robust-cut-rank-modular-wrap/README.md`, read verbatim), GitHub PR #42, December 12, 2026 (`https://github.com/Foundation-0/ground0/pull/42`).
   - Provides a single-cut $I_{12}$ verifier (20/24 exact ceiling hits) and modular-wrap kurtosis thresholds with an iso-moment regrouping counterexample. Does not treat simultaneous multi-cut attainment, composite denominators, or CP/slice rank.
6. **P. Wu and Q. Peng (`[WP26]`):** *Two-Error Stability for Abelian Code Tensors, Multipartite SLOCC Strong Converses and Rate Separations, and a Sharp Walsh-Hadamard Rank Phase Transition*, Zenodo preprint, December 13, 2026, `doi:10.5281/zenodo.25145386`.
   - Proves two-error Gaussian-cut stability for indicators of subgroups/affine cosets of finite abelian products, multipartite SLOCC strong converses, and a single-cut dyadic two-error rank phase transition at modulus exponent $k/2$ for the Walsh--Hadamard matrix $H_{2^k}$. Does not treat simultaneous multi-cut saturation for composite denominators on shared-index product tensors or CP/slice rank on $Y_n$.

## Summary

As of 2026-12-14, no earlier published paper, arXiv/Zenodo/Hexagon/Anonymath preprint, Palomar entry, or GitHub repository was found proving Theorems 1--9 or Computational result 1 of this manuscript. This log records our literature check and is not a claim of priority.
