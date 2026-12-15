# No coprime positive solutions to x² + yʲ = zᵏ (any arrangement) for j, k ≥ 6 or even j ≥ 6, k ≥ 5, or to x² ± y³ = zᵏ with y³ ≤ zᵏ for k ≥ 13, assuming two OpenAI preprints (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25246359.svg)](https://doi.org/10.5281/zenodo.25246359)

- **Read:** [fermat-catalan-exponent-two.pdf](fermat-catalan-exponent-two.pdf) · [web page](https://decomposition.ai/papers/fermat-catalan-exponent-two/) · [Zenodo record](https://zenodo.org/records/25246359)
- **Cite:** [doi:10.5281/zenodo.25246359](https://doi.org/10.5281/zenodo.25246359) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Diophantine Equations
- **Keywords:** generalized Fermat equation, Fermat–Catalan conjecture, Beal conjecture, spectral height inequality, Belyi covers, modular curve X(Γ(2) ∩ Γ₀(3)), interval arithmetic, computer-assisted proof

## Abstract

Assume Theorems 2.1, 3.1, 3.3 and Lemmas 2.2, 2.4 of the OpenAI preprint *Absolute spectral height inequalities on the projective line* (14 December 2026), eleven local and archimedean lemmas of the OpenAI preprint *Beal's conjecture and primes of order three* (same date; Lemmas 3.1–3.3, 4.1, 4.2, 5.1–5.3, 6.3, 6.5, 7.2) and, for one parity step in Theorem A, Corollary 7.3 of the latter. Neither preprint has been peer reviewed. Under these hypotheses we prove three theorems about pairwise coprime positive integers $x, y, z$.

- **Theorem A.** For all $r \ge 3$ and $k \ge 5$, none of $x^2 + y^{2r} = z^k$, $x^2 + z^k = y^{2r}$, $y^{2r} + z^k = x^2$ has a solution.
- **Theorem B.** For all $j, k \ge 6$, none of $x^2 + y^j = z^k$, $x^2 + z^k = y^j$, $y^j + z^k = x^2$ has a solution. More generally, every primitive sum $A = B + C$ of nonzero integers with $A$ 2-full and $B, C$ 6-full satisfies $\max(|A|, |B|, |C|) < 2^{98}$.
- **Theorem C.** For every $k \ge 13$, $x^2 + y^3 = z^k$ has no solution, and $x^2 - y^3 = z^k$ has none with $y^3 \le z^k$. For $8 \le k \le 12$ the paper gives explicit height bounds, for example $z^{11} < 2^{139}$ for $x^2 + y^3 = z^{11}$.

**Background.** Earlier unconditional results cover isolated exponents in these families: $x^2 + y^6 = z^k$ (Bennett and Chen, doi:10.2140/ant.2012.6.707), $x^2 + y^{2r} = z^k$ for $r = 3$ or for some $k$ (Bennett, Chen, Dahmen and Yazdani, doi:10.1142/S179304211530001X; Michaud-Jacobs, doi:10.1112/mtk.12127), and $x^2 + y^3 = z^k$ when $k$ is divisible by 6, 7, 8, 9, 10 or 15 (Poonen, Schaefer and Stoll, doi:10.1215/S0012-7094-07-13714-1, and later work), with $k = 11$ under GRH (Freitas, Naskręcki and Stoll, doi:10.1112/S0010437X19007693). An unrefereed preprint of Jaswal (doi:10.5281/zenodo.23088579) claims $k = 11, 17, 19$ unconditionally, $k = 25$ via a preprint reduction of Freitas and Stoll, and $k = 13, 23, 26, 29$ under GRH. Assuming Mochizuki's inter-universal Teichmüller theory, Zhou (arXiv:2510.05448v2) obtains $k \le 87$ for $(2, 3, k)$ and $\min\{j, k\} \le 15$ for $(2, j, k)$, in every orientation, including $y^3 > z^k$, which Theorem C does not cover; Chiba (doi:10.5281/zenodo.25212017) reports large computer searches of generalized Fermat equations. For $\{2, j, k\}$ with $j \ne k$ and $6 \notin \{j, k\}$, and for prime $k \ge 13$ in $x^2 + y^3 = z^k$, we found no earlier determination in peer-reviewed work. We found no earlier proof of Theorems A, B or C (arXiv, OpenAlex, Zenodo, GitHub including google-deepmind/formal-conjectures, and the openai/math repository, searched 15 December 2026); this is not a claim of priority. Several groups are working from the same December 14 preprints, so priority is provisional.

**Method.** The spectral height inequality is applied to explicit genus-0 Belyi covers: the covers $D$ and $X$ of the Beal preprint (over the rationals and the Gaussian integers) for Theorem A, a degree-4 cover and a degree-12 cover for Theorem B, and the degree-24 modular cover $X(\Gamma(2) \cap \Gamma_0(3)) \to X(1)$ for Theorem C. Local losses at 2 and 3 and the archimedean term (via interval Rouché bounds) give explicit single-exponential bounds on the largest term. Exact 128-bit enumerations then exclude every case below these bounds.

**Verification.** `covers/certify_all_cutoffs.py` certifies every cover identity (SymPy), local bound and height cutoff in 35-digit interval arithmetic (`mpmath.iv`). Independent Python code in `verify/` recomputes the bounds in exact rational and interval arithmetic, recomputes from the definitions the exact candidate counts of the three searches that find no solutions and of the descent search used for $k = 14, 16, 18$, enumerates small ranges by brute force, and runs mutation tests. `finite/replay.sh` rebuilds the three C++17 enumerators, including UBSan/ASan builds, runs their self-tests and reproduces every enumeration log exactly. The largest run (Theorem C, $k = 13$, all terms below $2^{115}$) takes about one minute on 18 cores. All scripts were replayed from a fresh unzip; logs are in the archive. The programs do not check the OpenAI preprints or the prose arguments joining the computed pieces.

**Scope and limits.** All three theorems are conditional on the cited OpenAI statements. Theorem C does not cover $x^2 + z^k = y^3$ or $y^3 + z^k = x^2$ with $y^3 > z^k$, and for $8 \le k \le 12$ it gives only height bounds. The signature $\{2, 5, k\}$ with odd $k \ge 7$ is not treated. The proofs are on paper and in exact computation and have not been refereed by human experts. Text and code were produced with substantial help from AI systems; the author directed the work. Original text CC BY 4.0; original code MIT.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [fermat-catalan-exponent-two.zip](fermat-catalan-exponent-two.zip) | 444,157 | `00a7cff71a0119ae2ce01cca6c6b5c01` |
| [fermat-catalan-exponent-two.pdf](fermat-catalan-exponent-two.pdf) | 282,825 | `231e282a42ebe12d4b6d521eeae34f12` |

## How to cite

```bibtex
@misc{pullagurla_fermat_catalan_exponent_two,
  author       = {Pullagurla, Aditya Reddy},
  title        = {No coprime positive solutions to x² + yʲ = zᵏ (any arrangement) for j, k ≥ 6 or even j ≥ 6, k ≥ 5, or to x² ± y³ = zᵏ with y³ ≤ zᵏ for k ≥ 13, assuming two OpenAI preprints (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25246359},
  url          = {https://doi.org/10.5281/zenodo.25246359}
}
```
