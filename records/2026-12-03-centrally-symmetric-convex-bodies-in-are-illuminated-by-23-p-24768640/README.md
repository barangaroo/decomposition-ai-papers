# Centrally symmetric convex bodies in ℝ⁴ are illuminated by 23 pairs of opposite directions (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-03 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24768640.svg)](https://doi.org/10.5281/zenodo.24768640)

- **Read:** [hadwiger_symmetric_4d_46.pdf](hadwiger_symmetric_4d_46.pdf) · [web page](https://decomposition.ai/papers/hadwiger-symmetric-4d-46/) · [Zenodo record](https://zenodo.org/records/24768640)
- **Cite:** [doi:10.5281/zenodo.24768640](https://doi.org/10.5281/zenodo.24768640) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** Hadwiger covering problem, illumination, convex bodies, centrally symmetric, homothetic covering, John position, interval arithmetic, computer-assisted proof, Lean 4, formal verification

## Abstract

Let $K \subset \mathbb{R}^4$ be a compact convex body with nonempty interior and $K = -K$. We prove that $K$ is illuminated by $23$ pairs of opposite directions $\{\pm d_1, \dots, \pm d_{23}\}$. Consequently $K$ is covered by $46$ smaller positive homothetic copies $\lambda K \pm v_i$ ($i = 1, \dots, 23$) with one ratio $\lambda \in (0,1)$, so $c(K) \le c_\pm(K) \le 46$ and $H_4^s \le 46$.

**Method.** After an affine normalisation (John position followed by a rotation, Lemma 1), $K$ lies between the spindle $S_R = \operatorname{conv}(B_2^4 \cup \{\pm R e_1\})$ and an outer body $\Omega_R$, where $R \in [1,2]$ is the circumradius. The outer body uses an inequality derived from John's contact-point decomposition: for $R > \sqrt{3}$, every $x \in K$ with $\|x_\perp\|_2 \ge 1$ satisfies $|x_1| + \frac{R^2-3}{\sqrt{R^2-1}}\|x_\perp\|_2 \le R$ (Lemma 3, proved in full by a quadratic-form argument). One fixed set $U_{46}$ of $46$ unit vectors, built from a regular icosahedron and dodecahedron in $e_1^\perp$ and invariant under their symmetry group $I_h$ of order $120$, illuminates every normalised $K$.

**Verification.** Using $I_h$, illumination reduces to an explicit inequality on the parameter box $[1,2] \times [0,1]^3$. The script `verify_hadwiger_4d.py` (Python standard library only, integer interval arithmetic at scale $10^{15}$ with outward rounding, no floating point) certifies $\min(\mu_1,\mu_2,\mu_3) \le 0.984999963193163 < 1$ on $63{,}750$ boxes whose volumes sum exactly to that of the domain, in under $10$ s on an Apple Silicon Mac. It also checks the group $I_h$ and the set $U_{46}$ in exact $\mathbb{Q}(\sqrt{5})$ arithmetic. This script checks only the reduced statement, not the reduction to it. A separate floating-point audit (`test_polytopes_4d.py`) tests Lemma 3 and the illumination on sample polytopes; it is not part of the proof. How to verify: unzip the archive and run `python3 verify/verify_hadwiger_4d.py`.

**Lean 4 formalisation (version 2).** The folder `lean/` of the archive formalises the covering and illumination statements in Lean 4 (v4.33.1, Mathlib v4.33.1). The challenge file states four theorems for $K \subseteq \mathbb{R}^4$ compact, convex, with nonempty interior and centrally symmetric (about the origin or an arbitrary centre): covering by $23$ pairs $rK \pm v_i$ with $0 < r < 1$; covering by $46$ copies $rK + v_i$; illumination of every frontier point by one of $23$ opposite pairs $\pm d_i$ (some $t > 0$ with $x \pm t d_i \in \operatorname{int} K$); and, for every $n \ge 3$, Lemma 3 as a lemma about isotropic decompositions (the decomposition is a hypothesis). Inside the project, John's theorem for symmetric bodies, the aligned position, Proposition 1, the $I_h$ folding and the finite step are proved. The finite step uses its own certificate, separate from the Python run: a tree of $231$ boxes ($51$ for $R \in [1, 37/20]$, $180$ for $R \in [37/20, 2]$), each naming one of two test directions, checked by the Lean kernel with `decide` (no `native_decide`), with a proved soundness theorem for the checker. All four solution statements have the same kernel type as the challenge statements; `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for them and `[propext]` for the two certificate lemmas. The project builds in $44$ s on an Apple M5 Max with Mathlib already built; logs from a fresh unpack, including two mutation tests that the checks reject, are in the archive. The Python verifier remains an independent second check of the finite step.

**Prior work.** The bound for this class in the peer-reviewed literature known to us is $H_4^s \le 72$ (Arman, Bondarenko and Prymak, Canad. Math. Bull. 68(4) (2025), arXiv:2404.00547, Theorem 1). Zong (Period. Math. Hungar. 30 (1995)) proved $I(K) \le \beta(K)$ for symmetric $K$ (as reported by Bezdek and Khan, arXiv:1602.06040, Section 3.3.2); with Hadwiger's bound $3^n - 1$ on the translative kissing number this gives $c(K) \le 3^n - 1$, which is $80$ for $n = 4$. The bound $3^n - 1$, which follows from Zong 1995, is smaller than the bound of Arman, Bondarenko and Prymak for $n \ge 5$. Prymak and Shepelska (arXiv:1811.08962) proved $H_4 \le 96$ for all convex bodies in $\mathbb{R}^4$. The Zenodo record of C. Pieck (doi:10.5281/zenodo.24619922, 28 November 2026, not peer reviewed) states $H_4^s \le 60$ via a $60$-point covering of $S^3$ by caps of angular radius below $30^\circ$; we have not checked it. On 3 December 2026 we searched arXiv, the works citing Arman, Bondarenko and Prymak (OpenAlex), and Zenodo, and found no bound below $60$ for $H_4^s$; this is not a claim of priority. The same method gives $242$ in $\mathbb{R}^5$, which ties the known bound $3^5 - 1$; that case is not part of this record.

**Limits.** Non-symmetric bodies are not covered. The bound $46$ is far from the conjectured value $16$. Specialists in convex geometry have not reviewed this note.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hadwiger_symmetric_4d_46.pdf](hadwiger_symmetric_4d_46.pdf) | 133,267 | `be7356b850b4cbeac0f50c8dc7874add` |
| [hadwiger_symmetric_4d_46.zip](hadwiger_symmetric_4d_46.zip) | 241,537 | `76e0bfabb2a8a72bf858e67f56a15a13` |

## How to cite

```bibtex
@misc{pullagurla_hadwiger_symmetric_4d_46,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Centrally symmetric convex bodies in ℝ⁴ are illuminated by 23 pairs of opposite directions (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24768640},
  url          = {https://doi.org/10.5281/zenodo.24768640}
}
```
