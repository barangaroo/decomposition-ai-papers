# A finite criterion for rational De Groote equivalence of rational matrix multiplication schemes to integer schemes

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829787.svg)](https://doi.org/10.5281/zenodo.24829787)

- **Read:** [msy-rational-degroote-integer.pdf](msy-rational-degroote-integer.pdf) · [web page](https://decomposition.ai/papers/msy-rational-degroote-integer/) · [Zenodo record](https://zenodo.org/records/24829787)
- **Cite:** [doi:10.5281/zenodo.24829787](https://doi.org/10.5281/zenodo.24829787) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** fast matrix multiplication, De Groote equivalence, integer schemes, p-adic lattices, bilinear complexity, exact certificates

## Abstract

Moran, Schwartz and Yuan (arXiv:2602.13171v1, Section 5, Open Problem 1) ask for a necessary and sufficient condition for a fast matrix multiplication scheme to have an integer equivalent under De Groote actions. We answer the question for De Groote actions with rational coefficients. For a rational scheme $\mathcal{T}=\sum_{j=1}^r O_j\otimes P_j\otimes Q_j$ of format $\langle m,n,k\rangle$ with $m=\min(m,n,k)$, we prove that $\mathcal{T}$ has a $\mathrm{GL}(\mathbb{Q})$-De Groote equivalent with entries in $\mathbb{Z}$ if and only if, at every prime $p$ dividing a denominator, a finite integer linear program in per-term scaling exponents is feasible; its constraints are the $p$-adic integrality of the characteristic-polynomial coefficients of closed-loop products $O_{j_1}P_{j_2}Q_{j_3}\cdots$ of length at most $2m-1$. We also characterize equivalence over the ring of integers $\mathcal{O}_K$ of some number field (the rational relaxation of the program, equivalently integrality of all balanced trace monomials), and give three explicit $\langle 2,2,2\rangle$ schemes showing that $\mathrm{GL}(\mathbb{Q})$-equivalence to $\mathbb{Z}$, $\mathrm{GL}(\mathbb{C})$-equivalence to $\mathbb{Z}$, $\mathcal{O}_K$-equivalence and integrality of the uncrossed traces are strictly nested. Equivalence to $\mathbb{Z}$ under complex De Groote actions is not decided here. The theorems are proved on paper; the computational results are exact certificates checked by two independent programs. Preprint, not peer reviewed.

**Background.** Proposition 3 of Moran, Schwartz and Yuan (arXiv:2602.13171v1; ISSAC 2026, doi:10.1145/3815436.3815461) shows that a non-integral trace of a product of the matrices $O_jP_jQ_j$ rules out an integer equivalent. Berger, Absil, De Lathauwer, Jungers and Van Barel (arXiv:1902.03950v2, Section 5) give a necessary criterion, based on characteristic polynomials, for a real decomposition to be equivalent to one with entries in $q\mathbb{Z}$. Lemma 1 of the paper is in the line of work of Procesi (doi:10.1016/0001-8708(76)90027-X) and Bass (doi:10.2140/pjm.1980.86.15) on trace conditions and invariant lattices; these are cited as background and were not read. We searched arXiv, the works citing arXiv:2602.13171 and arXiv:1902.03950 (Semantic Scholar; the OpenAlex query was rate-limited that day), Zenodo and the web on 4 December 2026 and found no earlier necessary and sufficient criterion for integer equivalence under rational De Groote actions; this is not a claim of priority. Our earlier record doi:10.5281/zenodo.24561737 checked one instance of the obstruction direction.

**Method.** Integral equivalence is rephrased as the existence of three lattices stable under the scaled factors. A local-global intersection over $\mathbb{Z}[T^{-1}]$ reduces the problem to one prime at a time. At a prime, a lattice-stabilization lemma over discrete valuation rings, proved from the Amitsur-Levitzki identity, Shirshov's lemma and the Cayley-Hamilton theorem, shows that integrality of characteristic polynomials of words of length at most $2m-1$ suffices. Farkas duality turns infeasibility into balanced monomials with negative valuation. Computational results: integer schemes are recovered from a scrambled Strassen $\langle 2,2,2;7\rangle$ scheme and a scrambled $\langle 3,4,6;54\rangle$ scheme; 3 of the 9 denominator primes of a rational $\langle 4,4,4;48\rangle$ scheme are cleared and the other 6 are certified unclearable; every denominator prime of six rational schemes carries an obstruction, so Perminov's rational $\langle 4,4,8;95\rangle$ scheme and the rational $\langle 4,4,9;104\rangle$ scheme of the FMM catalogue (Sedoglavic, Lille) have no equivalent over any $\mathcal{O}_K$, and their smallest localization of $\mathbb{Z}$ is $\mathbb{Z}[1/30]$.

**Verification.** Run `python3 verify/verify_msy_certificates.py` and `python3 verify/cleanroom_verify_msy.py` (Python standard library only, exact rational arithmetic, certificates without floating-point literals). Four source files from the FMM catalogue are not redistributed (no licence stated); `data/schemes/DOWNLOAD.md` gives their URLs, retrieval date (4 December 2026) and SHA-256 values, which both programs check. With those files downloaded, runs from a fresh unzip on an Apple M5 Max with Python 3.9.6 took 3.0 s and 4.6 s; they check the matrix multiplication identities, every stored transformation, every obstruction monomial and the examples of Theorem 3, and reject 6 and 10 corrupted certificates. The second program was written separately with no shared code. The code does not check the proofs of Lemma 1 and Theorems 1-3. The heuristic search program that found the certificates (floating-point, NumPy/SciPy) is included but not trusted.

**Scope and limits.** Theorem 1 covers rational De Groote actions only. The finite criterion has up to $m\sum_{L\le 2m-1} r^{3L}$ inequalities and was not run in full on any scheme; the computational results rest on explicit certificates. The classical sources (Amitsur-Levitzki, Shirshov, Procesi, Bass, de Groote) were not read in full and no theorem numbers are cited from them. The proofs are not formalized and have not had outside review. Without the catalogue files, six of the ten obstructions of Table 1 are reported as skipped (not verified) and the programs exit with status 3. The bundled source schemes are Perminov's $\langle 4,4,8;95\rangle$ file (MIT licence, notice included) and the author's own lifts.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [msy-rational-degroote-integer-v1.zip](msy-rational-degroote-integer-v1.zip) | 204,688 | `4c328ab17733b4123b0070b6794ad1f0` |
| [msy-rational-degroote-integer.pdf](msy-rational-degroote-integer.pdf) | 123,934 | `2de1b8f9deb75edb9a046458dbae7d93` |

## How to cite

```bibtex
@misc{pullagurla_msy_rational_degroote_integer,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A finite criterion for rational De Groote equivalence of rational matrix multiplication schemes to integer schemes},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829787},
  url          = {https://doi.org/10.5281/zenodo.24829787}
}
```
