# A Barnes–Wall-type norm for odd-prime qudits from Wall's 1962 lattices, with exact values and a controlled-Clifford gate lower bound

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25570648.svg)](https://doi.org/10.5281/zenodo.25570648)

- **Read:** [qudit-wall-lattice-magic-norm.pdf](qudit-wall-lattice-magic-norm.pdf) · [web page](https://decomposition.ai/papers/qudit-wall-lattice-magic-norm/) · [Zenodo record](https://zenodo.org/records/25570648)
- **Cite:** [doi:10.5281/zenodo.25570648](https://doi.org/10.5281/zenodo.25570648) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** stabilizer states, qudits, Barnes-Wall lattice, cyclotomic lattice, magic states, controlled-Clifford gates, CCZ state, qutrit

## Abstract

For an odd prime $p$, G. E. Wall (Nagoya Math. J. 21, 1962, §4) defined a $\mathbb{Z}[\zeta_p]$-lattice and proved (p. 210) that it is spanned by the vectors $g_p^{\,n-r}\sum_{x\in C}\zeta_p^{f(x)}e_x$, where $C$ is an $r$-dimensional affine subspace of $\mathbb{F}_p^n$, $f$ has degree at most $2$ and $g_p$ is the quadratic Gauss sum. He described the lattice by $(1-\zeta_p)$-adic digits ((4.1.4)–(4.1.5)) and proved that, for the trace form, its minimal vectors are exactly these generators up to sign (Theorem 4.3.1). Up to the factor $g_p^n$ the generators are the $n$-qudit stabilizer states; for $p=3$ J. Prajapati (GitHub repository infinityscroll/strange-stabilizer-rank, commit 72798a4c7c, 16 August 2026) identified Wall's lattice with the span of qutrit stabilizer states and derived a stabilizer-rank bound for the Strange state. These results are used with credit and are not claimed here. Following the Barnes–Wall norm that Kalra and Sinha defined for qubits (Quantum 10, 2179, 2026), we define $\mathcal{N}^{(p)}(\phi)$ as the least trace norm of a lattice vector proportional to $\phi$ and prove the following. $\mathcal{N}^{(p)}\ge1$ with equality exactly on stabilizer states, and $\mathcal{N}^{(p)}$ is Clifford invariant. $\mathcal{N}^{(p)}(\phi_1\otimes\phi_2)\le\frac{p-1}{2}\mathcal{N}^{(p)}(\phi_1)\mathcal{N}^{(p)}(\phi_2)$, without the factor for $p=3$ or when $\phi_1$ has a Galois-balanced minimiser; for $p=5$, $v=2|0\rangle+(\zeta+\zeta^{-1})|1\rangle$ has $\mathcal{N}^{(5)}(v)=11/2$ and $\mathcal{N}^{(5)}(v\otimes v)=63/2>121/4$, whereas the qubit norm is multiplicative. For a measurement of one qudit in a stabilizer basis, $\sum_b\mathcal{N}^{(p)}(\phi_b)\le p\,\mathcal{N}^{(p)}(\phi)$; on $|S\rangle\otimes|S\rangle$ with $|S\rangle=(|1\rangle-|2\rangle)/\sqrt2$ both possible outcomes raise $\mathcal{N}^{(3)}$ from $4/3$ to $2$. A controlled-Clifford gate multiplies $\mathcal{N}^{(p)}$ by at most $p$, and $\mathcal{N}^{(p)}(|\mathrm{CCZ}_p\rangle^{\otimes m})=p^m$ for every odd prime $p$ and every $m\ge1$; so Clifford circuits with controlled-Clifford gates, clean ancillas and one-qudit stabilizer-basis measurements whose outcomes are, on every run, deterministic or of full support need at least $m$ controlled-Clifford gates to prepare $|\mathrm{CCZ}_p\rangle^{\otimes m}$, and $m$ suffice. For circuits whose only non-Clifford gates are $\mathrm{CCZ}_p$, an odd-prime version of the stabilizer nullity of Beverland, Campbell, Howard and Kliuchnikov (Quantum Sci. Technol. 5, 035009, 2020) would plausibly give the same count; what is added here is the bound for controlled-Clifford gates $C(U)$ with arbitrary Clifford $U$, and $\lceil n\log_3 2\rceil$ for $|N\rangle^{\otimes n}$. For qutrits $\mathcal{N}^{(3)}(|N\rangle^{\otimes n})=2^n$ for the Norrell state of Veitch, Mousavian, Gottesman and Emerson (New J. Phys. 16, 013009, 2014) and $\mathcal{N}^{(3)}(|S\rangle^{\otimes n})=2^n/3^{\lfloor n/2\rfloor}$. An approximate version satisfies $\mathcal{N}^{(p)}_{\delta+\delta_0}\le\frac{p+1}{12}(1+\delta_0^{-1})^2\chi^{(p)}_\delta$, by rounding in $A^*_{p-1}$. Preprint, not peer reviewed.

**Background.** Kliuchnikov and Schönnenbeck (arXiv:2404.17677) proved that the minimal vectors of the qubit Barnes–Wall lattices are stabilizer states, computed small qutrit and ququint cases, and remarked that the qutrit analogue lacks a tensor-product structure. Kalra and Sinha (arXiv:2503.04101v3, Definitions 34–35, Theorems 39, 42, 43) defined the qubit Barnes–Wall norm, proved its properties and bounded it by the controlled-$S$ count; their Problem 59 asks for a generalisation to $\mathbb{Z}[e^{i\pi/4}]$, where the Euclidean length fails because the ring is dense in $\mathbb{C}$. The same obstacle occurs for $\mathbb{Z}[\zeta_p]$ with $p\ge5$, and Wall's trace form removes it. The lattice also gives extent-versus-rank bounds; for $p\ge5$ these are weaker than bounds in the unrefereed records of Ma and Liu (doi:10.5281/zenodo.25472746) and Zhong (doi:10.5281/zenodo.25335759), and they are not claimed. We found no earlier statement of the results above (arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub, hexagonmath.org and the web, searched 23 December 2026; the arXiv channel of our search tool was rate-limited on every query and the arXiv searches were repeated by hand; zbMATH Open failed on one of seven queries; the citation services returned no usable list of works citing Kalra and Sinha, and we checked the four citing works listed on the journal page instead; log in the archive). This is not a claim of priority.

**Method.** Faithfulness is Wall's minimal-vector theorem. The measurement and gate bounds come from slicing: fixing one coordinate of a Gauss-normalised stabilizer vector gives vectors in $g_p^{-1}$ times the lattice, and $|g_p|^2=p$ at every embedding. The lower bound $p^m$ for $|\mathrm{CCZ}_p\rangle^{\otimes m}$ pairs a lattice vector with $|0\rangle^{\otimes 3m}$ and $|+\rangle^{\otimes 3m}$, uses $\sum_{x,y,z}\zeta^{xyz}=p(2p-1)$ and the arithmetic–geometric mean inequality; the qutrit and $p=5$ lower bounds use the degree condition in Wall's digit description. Figure 1 shows the exact qutrit values.

**Verification.** `verify/check_lattice.gp` (PARI/gp) builds the lattice from Clifford gates and computes the qutrit values for $n\le3$, $\mathcal{N}^{(3)}(|\mathrm{CCZ}_3\rangle)=3$ and the $p=5$ example by lattice membership and exact shortest-vector enumeration; it also confirms Wall's minimum and kissing numbers in small cases. `verify/check_values.py` checks the identities, the degree conditions, the $p=5$ norm bounds and the rounding lemma in exact arithmetic. `verify/stress.py`, independent of both, rebuilds the lattices from an explicit list of all stabilizer states, recomputes the memberships and requires 7 altered claims to fail. The Python files refuse to run under `python3 -O`.

**Scope and limits.** $\mathcal{N}^{(p)}$ is not monotone under measurements whose outcomes have partial support, and for $p=5$ it is not sub-multiplicative; the gate-count bound holds for the circuits described in the paper. The stabilizer-nullity argument for circuits with only $\mathrm{CCZ}_p$ gates is sketched but not checked in full; we have not compared with mana or other qudit monotones. Wall's theorems are cited from the 1962 journal version and confirmed by computation only in small cases. Prajapati's repository and the records of Ma–Liu and Zhong are unrefereed. The proofs were read by AI referees, not by specialists; nothing is formalised in a proof assistant.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [qudit-wall-lattice-magic-norm.pdf](qudit-wall-lattice-magic-norm.pdf) | 183,617 | `b25638403ce5dd8ac9039e24cdcf03cd` |
| [qudit-wall-lattice-magic-norm.zip](qudit-wall-lattice-magic-norm.zip) | 220,385 | `b08e26121ba2763c85202d409556484a` |

## How to cite

```bibtex
@misc{pullagurla_qudit_wall_lattice_magic_norm,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A Barnes–Wall-type norm for odd-prime qudits from Wall's 1962 lattices, with exact values and a controlled-Clifford gate lower bound},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25570648},
  url          = {https://doi.org/10.5281/zenodo.25570648}
}
```
