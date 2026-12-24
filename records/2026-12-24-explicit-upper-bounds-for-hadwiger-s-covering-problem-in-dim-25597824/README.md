# Explicit upper bounds for Hadwiger's covering problem in dimensions 5 to 15 and 20 (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v3 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25597824.svg)](https://doi.org/10.5281/zenodo.25597824)

- **Read:** [hadwiger-high-dim-bounds.pdf](hadwiger-high-dim-bounds.pdf) · [web page](https://decomposition.ai/papers/hadwiger-high-dim-bounds/) · [Zenodo record](https://zenodo.org/records/25597824)
- **Cite:** [doi:10.5281/zenodo.25597824](https://doi.org/10.5281/zenodo.25597824) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** Hadwiger covering problem, illumination, convex bodies, centrally symmetric, homothetic covering, random covering, Lean 4, formal verification, Mathlib

## Abstract

**Correction (version 3).** Several bounds of this note are not the best known bounds. For all convex bodies in dimensions $5$ to $8$, T. Tanaka's GitHub repository (first commit 3 December 2026 at 09:51 UTC, about eleven hours after version 1 of this record) states $H_5 \le 496$, $H_6 \le 1{,}319$, $H_7 \le 3{,}329$, $H_8 \le 8{,}073$, and A. Uyar's Zenodo preprint (doi:10.5281/zenodo.24852143, 5 December 2026 at 03:13 UTC) states $H_5 \le 403$, $H_6 \le 1{,}091$, $H_7 \le 2{,}760$, $H_8 \le 6{,}780$, against $614$, $1{,}570$, $3{,}849$, $9{,}156$ here. For centrally symmetric bodies Uyar states $H_5^s \le 233$, $H_6^s \le 724$, $H_7^s \le 2{,}182$, $H_8^s \le 6{,}130$, against $240$, $726$, $2{,}184$, $6{,}558$ here. Tanaka's repository also states $H_d \le 2^{d-1}d(\log d + \log\log d + O(1))$, half the leading term of the asymptotic bounds here. Neither source is peer reviewed and we have not checked their proofs. For the explicit dimensions $9$ to $15$ and $20$ we found no smaller explicit bound (search of 24 December 2026; arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub and the Hexagon catalogue). This is not a claim of priority. The bound $3^n - 3$ of Theorem 1 follows from known facts (Zong's comparison with the blocking number, Hadwiger's bound $3^n - 1$ and Groemer's equality case) plus a parity step. Table 1 and Figure 1 of the paper compare the bounds with their dates. The theorems, proofs, Lean files and numbers are those of version 2.

Let $H_d$ be the largest number of smaller positive homothets needed to cover a convex body in $\mathbb{R}^d$, and $H_d^s$ the same quantity for centrally symmetric bodies (Hadwiger's covering problem; the conjecture $H_d = 2^d$ is open for $d \ge 4$). This note proves explicit upper bounds in dimensions $5$ to $15$ and $20$. The proofs are given by hand and are formally verified in Lean 4.

**Centrally symmetric bodies (Theorem 2).** A random-covering argument in the line of Rogers (1957), with light sources sampled in opposite pairs and a packing of the uncovered thin shell, gives $H_n^s \le c_\pm(K) \le 15762,\ 36632,\ 83756,\ 188998,\ 421880,\ 933202,\ 2048398$ for $n = 9,\dots,15$ and $95933710$ for $n = 20$, and asymptotically $H_n^s \le 2^n\big(n\ln n + n\ln\ln n + (1-\ln 2)n + O(n\ln\ln n/\ln n)\big)$. Here $c_\pm(K)$ counts directions in opposite pairs.

**General bodies (Theorem 3).** A sharpened constant in Gorodzha's method (arXiv:2609.23913): his overlap-energy covering measure combined with random sampling and a thin-shell packing by translates of the symmetric core gives $H_5 \le 614$, $H_6 \le 1570$, $H_7 \le 3849$, $H_8 \le 9156$, $H_9 \le 21302$, $H_{10} \le 48714$, up to $H_{15} \le 2588662$ and $H_{20} \le 117919709$, and asymptotically $H_d \le 2^d\big(d\ln d + d\ln\ln d + d + O(d\ln\ln d/\ln d)\big)$. The rate $2^d d\ln d$ is Gorodzha's. Theorem 3 is machine-checked using a finite-set version of the overlap-energy lemma, so its correctness does not depend on the unrefereed preprint; the method is Gorodzha's.

**All centrally symmetric bodies (Theorem 1).** For every $n \ge 2$ and every centrally symmetric convex body $K \subset \mathbb{R}^n$, $c_\pm(K) \le 3^n - 3$, by a packing and parity argument, $2$ below the bound $3^n - 1$.

**How verified.** Lean 4 v4.33.1 with Mathlib v4.33.1 (folder `lean/`, unchanged from version 2): the challenge file states $29$ theorems using only standard Mathlib definitions (Theorems 1, 2', 3' with their parametric hypotheses, Corollaries 2A and 3A, and all $24$ explicit values); the solution proves each with a statement that is the identical kernel expression, using only the axioms propext, Classical.choice and Quot.sound (the `#print axioms` output is in `logs/axioms.log`). The values for $n=5,\dots,8$ are instances of Theorem 1; the other $20$ are checked by kernel evaluation (`rfl`, no `native_decide`) of natural-number checkers with proved soundness theorems. Rebuilt from a fresh unzip for version 3 in 89.88 s on an Apple M5 Max (18 cores, 128 GB, macOS 27.2.1), reusing local Mathlib build files of the same revision. The Python script `verify/verify_high_dim.py` (standard library) evaluates the theorem formulas exactly with outward rounding (0.28 s); the stress file `verify/stress.py` recomputes them by other routes, shows that the stated parameters certify no smaller bound, and rejects 24 mutations (1.39 s). Neither script checks proofs. How to verify: unzip the archive, run `python3 verify_high_dim.py` and `python3 stress.py` in `verify/`, and the Lean commands in the README.

**Limits.** Specialists have not reviewed the note. That the formal definitions express the notions in the paper must be read off the challenge file (Section 6 of the paper). Gorodzha's Proposition 1 for compact sets is not formalized and not used by the formal proof. Dimensions $16$ to $19$ and above $20$ were not evaluated. Prior work cited: Tanaka (GitHub, 2026), Uyar (doi:10.5281/zenodo.24852143), Arman, Bondarenko and Prymak (arXiv:2404.00547, Canad. Math. Bull. 2025), Gorodzha (arXiv:2609.23913), Rogers (1957), Rogers and Zong (1997), G. Fejes Tóth (2009), Zong (1995), Groemer (1961), Talata (2005), Wu (2014), Naszódi (2016), Livshyts and Tikhomirov (2018), Stein (1956).

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hadwiger-high-dim-bounds.zip](hadwiger-high-dim-bounds.zip) | 306,117 | `ee22673ba3ed9cf4cf216f020574ae54` |
| [hadwiger-high-dim-bounds.pdf](hadwiger-high-dim-bounds.pdf) | 160,446 | `3a1b46e93e68e1088be0aa08e8c7223b` |

## How to cite

```bibtex
@misc{pullagurla_hadwiger_high_dim_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Explicit upper bounds for Hadwiger's covering problem in dimensions 5 to 15 and 20 (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v3},
  doi          = {10.5281/zenodo.25597824},
  url          = {https://doi.org/10.5281/zenodo.25597824}
}
```
