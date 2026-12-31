# How much stabilizer Rényi entropy can one controlled-Clifford gate create? A sharp bound at integer orders, none at other orders

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25652871.svg)](https://doi.org/10.5281/zenodo.25652871)

- **Read:** [controlled-clifford-magic-capacity.pdf](controlled-clifford-magic-capacity.pdf) · [web page](https://decomposition.ai/papers/controlled-clifford-magic-capacity/) · [Zenodo record](https://zenodo.org/records/25652871)
- **Cite:** [doi:10.5281/zenodo.25652871](https://doi.org/10.5281/zenodo.25652871) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** stabilizer Rényi entropy, nonstabilizerness, magic, controlled-Clifford gates, amortized stabilizer Rényi entropy, Heisenberg-Weyl operators, qudits, stabilizer protocols, Gowers norms, mutually unbiased bases, quantum resource theory

## Abstract

The stabilizer Rényi entropy $M_\alpha=(1-\alpha)^{-1}\log P_\alpha$ of a pure qudit state measures its distance from the stabilizer states, where $P_\alpha$ is the normalized sum of $|\langle\psi|W|\psi\rangle|^{2\alpha}$ over all Heisenberg–Weyl operators $W$. For a Clifford gate $V=\sum_{j=0}^{r-1}|j\rangle\langle j|\otimes U_j$ controlled by an $r$-level register, acting on any number of qudits of any local dimensions and on any pure input (with or without a reference system), we prove $P_\alpha(\Psi)\le r^{2\alpha-1}P_\alpha(V\Psi)$ for every integer $\alpha\ge2$. Hence $V$ raises $M_\alpha$ by at most $\frac{2\alpha-1}{\alpha-1}\log r$, independently of the number of target qudits (for a qubit control and $\alpha=2$: 3 bits). For every target dimension $d\ge2$ the supremum of the increase over all such gates and inputs is exactly $\frac{2\alpha-1}{\alpha-1}\log r$ for $\alpha\in\{2,3,\dots\}$, attained in the limit by controlled quadratic-phase Clifford gates built from finite-field trace forms and the Chinese remainder theorem, and it is $+\infty$ for every other $\alpha>0$, including $M_1$ (Theorem 2). Preprint, not peer reviewed.

**Background.** Liu, Haug, Cai, Aolita and Roth (arXiv:2612.16497) showed that many $n$-target controlled-Clifford gates need $\Theta(n)$ $T$ gates even approximately; integer-order stabilizer Rényi entropies cannot detect this cost (at the other orders the increase is unbounded, but there $M_\alpha$ is not a monotone: stabilizer protocols alone can increase it). Zhu, Chen, Liu, Yu, Shen and Wang (arXiv:2409.06659) introduced the amortized stabilizer Rényi entropy of a unitary, computed it for $T$ and $\mathrm{CCZ}$ and proved $M_2^{\mathcal A}(U)\le2n$ for $n$-qubit $U$; we found no earlier bound for controlled Cliffords that does not grow with $n$. Measurement monotonicity of $M_\alpha$ at integer orders is due to Leone and Bittel (qubits), Turkeshi, Tirrito and Sierant (prime $d$), Matsuda, Hoshino, Oshikawa and Ashida ($\gcd(\alpha,d)=1$) and the author's earlier preprint (Zenodo record 25513770 (https://zenodo.org/records/25513770), all $d$). A dated search on 26 December 2026 (arXiv, OpenAlex with citing works, Semantic Scholar, Crossref, TheoremSearch, zbMATH Open, Zenodo, DataCite, Hexagon, Palomar, GitHub) found no earlier statement of Theorem 2; this is not a claim of priority.

**Method and further results.** For controlled Cliffords the upper bound needs only the known single-qudit measurement inequality, a lower bound for the output moment on the centralizer of the control, and Hölder's inequality. It extends to unitaries that map the joint eigenspaces of any commuting group $K$ of Weyl operators to one another by blocks preserving $P_\alpha$ (for example Clifford blocks), using a weighted measurement inequality for $K$, $P_\alpha(\psi)\le(\sum_\chi p_\chi P_\alpha(\phi_\chi)^{1/(2\alpha)})^{2\alpha}$ (Theorem 1; for qubits and prime $d$ it follows from the single-qudit inequality, for composite $d$ it covers groups such as $\langle Z_4^2\otimes Z_4^2,X_4^2\otimes X_4^2\rangle$ that are not Clifford-equivalent to single-qudit measurements). The same moment bound shows that $\|v\|_{W,2\alpha}=P_\alpha(v)^{1/(4\alpha)}\|v\|_2$ is a Clifford-invariant norm for every integer $\alpha\ge2$ (at $\alpha=2$ it is the Gowers $U^3$ norm of the amplitudes, whose triangle inequality is classical) and that $P_\alpha^{1/(4\alpha)}$ is 1-Lipschitz in the trace distance of pure states, sharply (Theorem 4). Consequences (Theorem 3): $P_\alpha(\Psi)\le(\sum_j|c_j|)^{4\alpha}P_\alpha(U\Psi)$ for $U=\sum_jc_jC_j$ with Clifford $C_j$; a local gate on a factor of dimension $D_A$ changes $M_\alpha$ by at most $\log(D_A^2-1)$; a submartingale for adaptive protocols; exact moments $P_\alpha(|\mathrm{CCZ}_p\rangle)=p^{-3}+3(p-1)p^{-2\alpha}+(p-1)^3p^{-3\alpha}$ for odd primes $p$, and at least $c_dm$ controlled Cliffords of control dimension $d$ to prepare $m$ copies of $|\mathrm{CCZ}_d\rangle$ exactly ($c_2=0.5135$, $c_3=0.6381$, $c_p\to1$). On finite abelian groups (Theorem 5), coset-wise Clifford transforms change $\|f\|_{U^3}^8$ by at most $[G:H]^{\pm3}$, and $\|f\|_{U^3(G)}^2\le\mathbb{E}_{c\in G/H}\|f_c\|_{U^3(H)}^2$ (the latter also follows from classical facts).

**Verification.** Three Python programs written separately (standard library; exact cyclotomic arithmetic with sympy; outward-rounded interval arithmetic with mpmath; numpy) check every statement on finite cases, and a stress file recomputes key quantities by other routes (literal $U^3$ cube averages, brute-force moments), tests random controlled Clifford circuits and the excluded order $\alpha=3/2$, and rejects deliberately false variants; together 25 false variants are rejected and every script refuses `python3 -O`. They run in about a minute on Apple Silicon. They do not check the proofs for general parameters.

**Scope and limits.** Pure states only. The proofs are on paper, checked by AI referees, not peer reviewed. The case $d\ge3$, non-integer $\alpha>1$ of Theorem 2 uses the proof of Theorem 8 of Zenodo record 25513770 (https://zenodo.org/records/25513770). The exponent in the Clifford-decomposition bound is known only to lie between $4\alpha-2$ and $4\alpha$. Code MIT, text CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [controlled-clifford-magic-capacity.pdf](controlled-clifford-magic-capacity.pdf) | 226,108 | `6a4071667805ec0e7d99c66faf6fe396` |
| [controlled-clifford-magic-capacity.zip](controlled-clifford-magic-capacity.zip) | 337,914 | `8db2b99c76c4c56734a9e796bc5d72e6` |

## How to cite

```bibtex
@misc{pullagurla_controlled_clifford_magic_capacity,
  author       = {Pullagurla, Aditya Reddy},
  title        = {How much stabilizer Rényi entropy can one controlled-Clifford gate create? A sharp bound at integer orders, none at other orders},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25652871},
  url          = {https://doi.org/10.5281/zenodo.25652871}
}
```
