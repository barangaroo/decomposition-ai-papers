# Explicit upper bounds for Hadwiger's covering problem in dimensions 5 to 15 and 20 (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-03 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24768593.svg)](https://doi.org/10.5281/zenodo.24768593)

- **Read:** [hadwiger-high-dim-bounds.pdf](hadwiger-high-dim-bounds.pdf) · [web page](https://decomposition.ai/papers/hadwiger-high-dim-bounds/) · [Zenodo record](https://zenodo.org/records/24768593)
- **Cite:** [doi:10.5281/zenodo.24768593](https://doi.org/10.5281/zenodo.24768593) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** Hadwiger covering problem, illumination, convex bodies, centrally symmetric, homothetic covering, random covering, Lean 4, formal verification, Mathlib

## Abstract

Let $H_d$ be the largest number of smaller positive homothets needed to cover a convex body in $\mathbb{R}^d$, and $H_d^s$ the same quantity for centrally symmetric bodies (Hadwiger's covering problem; the conjecture $H_d = 2^d$ is open for $d \ge 4$). This note proves explicit upper bounds in dimensions $5$ to $15$ and $20$. The proofs are given by hand and are formally verified in Lean 4.

**Centrally symmetric bodies (Theorem 2).** A random-covering argument in the line of Rogers (1957), with light sources sampled in opposite pairs and a packing of the uncovered thin shell, gives $H_n^s \le c_\pm(K) \le 15762,\ 36632,\ 83756,\ 188998,\ 421880,\ 933202,\ 2048398$ for $n = 9,\dots,15$ and $95933710$ for $n = 20$, and asymptotically $H_n^s \le 2^n\big(n\ln n + n\ln\ln n + (1-\ln 2)n + O(n\ln\ln n/\ln n)\big)$. Here $c_\pm(K)$ counts directions in opposite pairs. The strongest earlier values we found are $19682$ ($n=9$, from $3^n-1$) and $49608$ ($n=10$, Arman, Bondarenko and Prymak); combining Rogers and Zong (1997) with G. Fejes Tóth (2009) gives linear coefficient $1$. We found no earlier bound of this form with coefficient below $1$ in G. Fejes Tóth (2009), Naszódi (2016), Livshyts and Tikhomirov (2018) or Arman, Bondarenko and Prymak (searched 3 December 2026); we could not read Naszódi's 2010 Positivity paper. This is not a claim of priority.

**General bodies (Theorem 3).** A sharpened constant in Gorodzha's method (arXiv:2609.23913): his overlap-energy covering measure combined with random sampling and a thin-shell packing by translates of the symmetric core gives $H_5 \le 614$, $H_6 \le 1570$, $H_7 \le 3849$, $H_8 \le 9156$, $H_9 \le 21302$, $H_{10} \le 48714$, up to $H_{15} \le 2588662$ and $H_{20} \le 117919709$, and asymptotically $H_d \le 2^d\big(d\ln d + d\ln\ln d + d + O(d\ln\ln d/\ln d)\big)$. The rate $2^d d\ln d$ is Gorodzha's. For comparison, our optimisation of Gorodzha's Proposition 3 over $\delta$ gives $917$ at $d=5$ and $66680$ at $d=10$; Gorodzha gives no numerical table, and the constant $1+2\ln 2$ for his explicit bound is our analysis. Theorem 3 is machine-checked using a finite-set version of the overlap-energy lemma, so its correctness does not depend on the unrefereed preprint; the method is Gorodzha's.

**All centrally symmetric bodies (Theorem 1).** For every $n \ge 2$ and every centrally symmetric convex body $K \subset \mathbb{R}^n$, $c_\pm(K) \le 3^n - 3$, by a packing and parity argument; this is only $2$ below the bound $3^n-1$ that follows from Zong (1995) (see Bezdek and Khan, arXiv:1602.06040), and gives $240,\ 726,\ 2184,\ 6558$ for $n = 5,6,7,8$. The formal proof does not use Groemer's theorem.

**How verified.** Lean 4 v4.33.1 with Mathlib v4.33.1 (folder `lean/`): the challenge file states $29$ theorems using only standard Mathlib definitions (Theorems 1, 2', 3' with their parametric hypotheses, Corollaries 2A and 3A, and all $24$ explicit values); the solution proves each with a statement that is the identical kernel expression, using only the axioms propext, Classical.choice and Quot.sound. In the corollaries the error term is $C\,n\ln\ln n/\ln n$ with an existentially quantified $C$; the explicit constants ($35$ and $170$) are chosen in the proofs. The values for $n=5,\dots,8$ are instances of Theorem 1; the other $20$ are checked by kernel evaluation (`rfl`, no `native_decide`) of natural-number checkers with proved soundness theorems. A mutation test confirms that $B = 613$ is rejected for $d=5$ and $B = 15760$ for $n=9$. Build (2718 jobs) about $45$ s on an Apple M5 Max, reusing local Mathlib build files of the same revision; commands, expected output and logs are in the README. The Python script `verify/verify_high_dim.py` (standard library) also evaluates the theorem formulas exactly; it does not check proofs.

**Limits.** Specialists have not reviewed the note. That the formal definitions express the notions in the paper must be read off the challenge file (Section 6 of the paper). Gorodzha's Proposition 1 for compact sets is not formalized and not used by the formal proof. Dimensions $16$ to $19$ and above $20$ were not evaluated. Prior work cited: Arman, Bondarenko and Prymak (arXiv:2404.00547, Canad. Math. Bull. 2025), Gorodzha (arXiv:2609.23913), Rogers (1957), Rogers and Zong (1997), G. Fejes Tóth (2009), Zong (1995), Groemer (1961), Naszódi (2016), Livshyts and Tikhomirov (2018), Stein (1956).

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hadwiger-high-dim-bounds.pdf](hadwiger-high-dim-bounds.pdf) | 124,878 | `324ec8c0bad7791b9a879f6687c71526` |
| [hadwiger-high-dim-bounds.zip](hadwiger-high-dim-bounds.zip) | 248,351 | `f267e2195302e13c7439b39397a59487` |

## How to cite

```bibtex
@misc{pullagurla_hadwiger_high_dim_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Explicit upper bounds for Hadwiger's covering problem in dimensions 5 to 15 and 20 (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.24768593},
  url          = {https://doi.org/10.5281/zenodo.24768593}
}
```
