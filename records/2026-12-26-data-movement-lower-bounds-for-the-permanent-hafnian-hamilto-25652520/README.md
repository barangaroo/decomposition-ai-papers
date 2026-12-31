# Data-movement lower bounds for the permanent, hafnian, Hamiltonian cycle polynomials and immanants, conditional on unrefereed openai/math results and an earlier preprint

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-26 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25652520.svg)](https://doi.org/10.5281/zenodo.25652520)

- **Read:** [permanent-immanant-io-lower-bounds.pdf](permanent-immanant-io-lower-bounds.pdf) · [web page](https://decomposition.ai/papers/permanent-immanant-io-lower-bounds/) · [Zenodo record](https://zenodo.org/records/25652520)
- **Cite:** [doi:10.5281/zenodo.25652520](https://doi.org/10.5281/zenodo.25652520) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Rigidity & Complexity
- **Keywords:** I/O complexity, red-blue pebble game, communication lower bounds, permanent, hafnian, Hamiltonian cycle polynomial, immanants, characters of the symmetric group, class sums, algebraic complexity, border complexity, external memory

## Abstract

**Status.** The I/O lower bounds of this preprint are conditional. Theorems 2a and 2b assume Lemmas 1–5 of our earlier preprint doi:10.5281/zenodo.25643113 (with a variant of its Lemma 6 proved here as Lemma 2.3), which rest on the unrefereed spectral-price development of the *openai/math* release (commit `25d68c07` of 19 December 2026; manuscripts dated 24 November 2026) giving the matrix multiplication exponent $9/4$; the only upstream statement it uses, `TripodExtract.sharp_tripod`, is checked in Lean with standard axioms only. Theorems 3a, 3b and Corollary 3.2 assume circuit lower bounds stated in two unrefereed *openai/math* manuscripts that are not formalized. Theorem 1, Corollary 1.1, Lemma 2.1 and Lemma 3.1 are unconditional. Proofs on paper, checked by AI referees; preprint, not peer reviewed.

**Results.** Data movement is counted as word transfers between a fast memory of $M$ words and slow memory (red–blue pebble game), or words communicated by each of $P$ processors, for every formal rational algorithm (divisions, recomputation, unbounded degree). Lemma 2.1 (unconditional): six affine substitutions over $\mathbb{Z}$ whose multidegree-$(1,1,1)$ parts are $\operatorname{tr}(ABC)$ for the permanent, the determinant, the hafnian and the directed and undirected Hamiltonian cycle polynomials, and $\chi_\lambda(\mu)\operatorname{tr}(ABC)$ for immanants on $\mu=(3,1^{N-3}),(5,1^{N-5}),(3,3,1^{N-6})$. Theorem 1 (unconditional): $C_3^2-(3N-20)C_3-5C_5-2C_{(3,3)}=\tfrac23\binom N2(N-8)e+4C_2^2$ in $Z(\mathbb{Z}[S_N])$ for $N \ge 6$; hence (Corollary 1.1, part 1 due to T. Y. Lee, arXiv:2601.01379v2) no irreducible character of $S_N$, $N \ge 9$, vanishes on all three cycle types, and at $N=8$ only $\chi_{(4,2,1,1)}$ does. Theorem 2a, assuming Lemmas 1–5 of the earlier preprint doi:10.5281/zenodo.25643113 [P26]: $W_{\mathrm{tot}} \ge 0.2854\,(n_1n_2n_3)^{3/4}/M^{1/8}-16PM$ with $n_i=\lfloor (N+i-1)/3\rfloor$ for $\mathrm{Per}_N$, $\mathrm{Haf}_{2N}$, $\mathrm{HC}_N$ over every field, the same shape for $\mathrm{UHC}_N$ ($N\ge 9$), and $0.2854\,B_{\mathrm{Imm}}(N)/M^{1/8}-16PM$ with $B_{\mathrm{Imm}}(N)\sim N^{9/4}/27$ for every immanant ($N \ge 9$, characteristic not dividing $\gcd(\chi_\lambda(3),\chi_\lambda(5),\chi_\lambda(3,3))$). Theorem 2b: with unbounded local memory, $W_{\max} > \tfrac12 (n_1n_2n_3)^{2/3}/P^{8/9}-D_{\mathrm{gen}}$ for these single-scalar polynomials and $\det_N$. The bounds of Theorem 2a exceed the trivial input-reading bound only for $N$ above about $3.0\cdot 10^{6}\sqrt M$ to $3.6\cdot 10^{9}\sqrt M$, depending on the polynomial; their interest is the exponent $9/4>2$ for every algorithm. Lemma 3.1 (unconditional): an algorithm with $W_{\mathrm{tot}}$ transfers yields a circuit of size at most $(2M+1)(W_{\mathrm{tot}}+P)\binom{M+d}{d}$ for the degree-$d$ part of any single-variable projection, in every characteristic. Theorem 3a (assuming the circuit lower bounds): $W_{\mathrm{tot}}+P \ge \exp(\tfrac c2(\log N)^2/(\log\log N)^2)$ for $\mathrm{HC}_N$, and for $\mathrm{Per}_N$, $\mathrm{Haf}_{2N}$ outside characteristic 2, when $M \le N^{c'/\sqrt{\log\log N}}$, and $W_{\mathrm{tot}}+P \ge N^C$ when $M \le N^{\alpha(C,\chi)}$; Theorem 3b gives $q^{\Omega(\sqrt r)}$ and $n^{\Omega((\log n)^{1/12})}$ for square-grid state sums. With the determinant upper bound of doi:10.5281/zenodo.25643113 this separates $\det_N$ from $\mathrm{Per}_N$ in external memory outside characteristic 2, conditionally (Corollary 3.2). The constants $c$, $c'$, $\alpha$ are not explicit.

**Background.** Classical I/O lower bounds fix a computation graph (Hong and Kung 1981; Ballard, Demmel, Holtz and Schwartz 2011, 2012). Our earlier preprint (doi:10.5281/zenodo.25643113) proved bounds for every formal rational algorithm for the determinant and other problems of linear algebra under the same 9/4 framework, but not for the permanent, hafnian, Hamiltonian cycle polynomials or immanants. The class-sum products in Theorem 1 are classical: Tout (2019, doi:10.13069/jacodesmath.560404) states identity (1) and the coefficient $3N-8$; Katriel (1989, doi:10.1002/qua.560350402) computed the product of the class of 3-cycles with an arbitrary class, of which (2) should be a special case (we have not read it); Lee (2026) obtained the relation behind Corollary 1.1 by a Gröbner basis computation. Theorem 1 is a short reproof of known material. Multi-service searches on 26 December 2026 (arXiv, OpenAlex with citers, TheoremSearch, zbMATH Open, Zenodo, DataCite, Hexagon, GitHub and a local copy of 230 public research repositories; 690 hits) found no other earlier proof of these statements; this is not a claim of priority.

**Method.** Theorems 2a–2b evaluate the algorithm in a nilpotent jet ring along a line that avoids every denominator, split the $(1,1,1)$-jet into communication segments of bounded flattening ranks, and compare the tripod functional of $\operatorname{tr}(ABC)$ with the sum over segments. Lemma 3.1 expands each load-free interval in a truncated polynomial ring; Theorems 3a–3b combine it with the upstream degree-component border circuit lower bounds.

**Verification.** Three separately written Python verifiers and a stress file (exact integer, rational and finite-field arithmetic; SymPy) check the class-sum identity (by multiplication for $N \le 12$ and on all characters for $N \le 30$), the six projections on small cases, the constants ($216/100 < H_{\max} < 217/100$ by Sturm sequences and by interval bisection), the compiler of Lemma 3.1 and the inequalities used, refuse `python3 -O`, and reject 37 deliberately false variants, in under 2 minutes in total on Apple Silicon. A fifth script checks the 20 cited upstream labels at their lines. They do not check the asymptotic arguments. `lean/TripodExtract.lean` is checked with `lake env lean` inside the pinned *openai/math* project (toolchain v4.34.1), axioms `propext`, `Classical.choice`, `Quot.sound`.

**Scope and limits.** All lemmas and theorems are proved on paper and are not peer reviewed; the conditional ones rely on unreviewed upstream preprints, an unreviewed upstream Lean development and our earlier unreviewed preprint. In Theorem 3a(3) we apply an upstream completeness lemma to grouped powers, which the upstream manuscript states only for the basic family. For immanants in positive characteristic a gcd condition is needed (the gcd is 2 for $\lambda=(6,3)$). The gap between Theorem 2a and Theorem 3a at polynomial fast memory, such as $M=N^{1/2}$, is open. `lean/TripodExtract.lean` contains a renamed copy of an Apache-2.0 lemma of *openai/math*. Code MIT, text CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [permanent-immanant-io-lower-bounds.zip](permanent-immanant-io-lower-bounds.zip) | 325,535 | `123e5991c034cc3294ebe7a98ddc1d68` |
| [permanent-immanant-io-lower-bounds.pdf](permanent-immanant-io-lower-bounds.pdf) | 220,047 | `1adc69c40a9ce76774fe62b1e1eb48ef` |

## How to cite

```bibtex
@misc{pullagurla_permanent_immanant_io_lower_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Data-movement lower bounds for the permanent, hafnian, Hamiltonian cycle polynomials and immanants, conditional on unrefereed openai/math results and an earlier preprint},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25652520},
  url          = {https://doi.org/10.5281/zenodo.25652520}
}
```
