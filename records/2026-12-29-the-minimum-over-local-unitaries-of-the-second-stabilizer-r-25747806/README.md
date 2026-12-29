# The minimum over local unitaries of the second stabilizer Rényi entropy of bipartite qubit states with equal Schmidt coefficients

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-29 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25747806.svg)](https://doi.org/10.5281/zenodo.25747806)

- **Read:** [flat-qubit-schmidt-ranks.pdf](flat-qubit-schmidt-ranks.pdf) · [web page](https://decomposition.ai/papers/flat-qubit-schmidt-ranks/) · [Zenodo record](https://zenodo.org/records/25747806)
- **Cite:** [doi:10.5281/zenodo.25747806](https://doi.org/10.5281/zenodo.25747806) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** nonlocal magic, stabilizer Rényi entropy, nonstabilizerness, Schmidt decomposition, qubits, Pauli moments, local unitaries, Clifford group, computer-assisted proof

## Abstract

For a pure state of two qubit registers of any sizes whose $R$ nonzero Schmidt coefficients are all equal, we determine the minimum of the second stabilizer Rényi entropy over all local unitaries, for every Schmidt rank $R$, and describe all minimizers. Preprint, not peer reviewed; computer-assisted.

**Results.** (1) The minimum is $-\log_2(f(R)/R^4)$, where $f(R)$ counts the affine cubes of binary labels below $R$; for a power of two $a$ and $0\le b\le a$, $f(a+b)=a^4+14a\,g(b)+f(b)$ and $g(a+b)=a^3+6ab^2+g(b)$, with $f(a)=a^4$, $g(a)=a^3$. For example the minimum at rank three is $\log_2(9/5)$, and it is zero at every power of two. (2) The minimum is attained by $R^{-1/2}\sum_{i<R}|i,i\rangle$, which pairs the first $R$ binary labels, and up to local Clifford operations and a global phase this is the only minimizer. The registers may have different sizes. (3) The key step: for every orthogonal projection $E$ of rank $R$ on qubits, the Pauli fourth-moment cube sum $\Phi(E)$ is at most $f(R)$, with equality only on Clifford conjugates of the prefix projection.

**Background.** This proves the equal-coefficient case of the computational-basis conjecture, proposed by Torre, Franchini and Giampaolo, by Liu and Cui, and by Franchini and Giampaolo, and stated as Conjecture 1 of P. Sierant (arXiv:2609.13106v2) and problem E27 of Open Quantum Problems, for every rank and every qubit bipartition. Sierant proved the conjecture for dyadic-staircase spectra, which include flat spectra of power-of-two rank, and for rank at most six. H. Xiao (doi:10.5281/zenodo.24432657) treated rank seven, Y. Yu (doi:10.5281/zenodo.24658459) three qubits per side, a preprint by Saturnboots on GitHub rank at most eight on arbitrary registers, Y.-G. Yang (GitHub, computation-and-complexity-01, entry R059) ranks eight and nine with at most four qubits per side, and a research note directed by A. Singh (GitHub, oo-research) spectra with at least $d-2$ equal amplitudes on two equal registers, which include flat ranks $2^n-2$ and $2^n-1$ on two $n$-qubit registers. The result is new for flat ranks of nine or more that are not powers of two (except rank nine with at most four qubits per side and ranks $2^n-2$, $2^n-1$ on two $n$-qubit registers) and for the description of all minimizers (arXiv, OpenAlex, Zenodo, GitHub including the E27 tracker, and the web; searched 29 December 2026); this is not a claim of priority.

**Method.** Cube identities express the stabilizer purity through affine maps of the three-cube into binary labels. Splitting a projection by its best Pauli and an induction on dimension and rank reduce the question to scalar inequalities between block traces, using a sharp fourth Pauli moment, a stabilizer inverse bound and a support-functional estimate. Three companion results, included in the archive with their own proofs and checks, supply the fourth-moment theorem, ranks just above a power of two, and flat ranks that are differences of two powers of two.

**Verification.** The remaining scalar cases are excluded by an exhaustive interval subdivision in exact integer arithmetic with outward rounding, over five parameter domains (1,123,567 leaves). An independently written program, with its own subdivision rule and mesh, covers the same domains (554,514 leaves). Both reject mutated coefficients and refuse disabled assertions. A separate exact test checks the fourth-moment row normalization and the six-test bound on prefix and rotated projections. A stress program checks bound (18), which alone controls the boxes near zero loss, exactly on the grid, and checks the equality characterization on all 65,536 subsets of a 16-element binary space. Each companion ships its own exact verifiers and stress tests.

**Scope and limits.** The analytic reductions are proved on paper and the finite steps by exact computation; the work was checked by AI referees, has not been peer reviewed and is not formalized. Spectra with unequal nonzero Schmidt coefficients remain open in general.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [flat-qubit-schmidt-ranks.zip](flat-qubit-schmidt-ranks.zip) | 1,114,372 | `abfb30ebfd156f510c4bc5138b82e48f` |
| [flat-qubit-schmidt-ranks.pdf](flat-qubit-schmidt-ranks.pdf) | 229,269 | `29a2633e315747bcc9003a9d50f28c3f` |

## How to cite

```bibtex
@misc{pullagurla_flat_qubit_schmidt_ranks,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The minimum over local unitaries of the second stabilizer Rényi entropy of bipartite qubit states with equal Schmidt coefficients},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25747806},
  url          = {https://doi.org/10.5281/zenodo.25747806}
}
```
