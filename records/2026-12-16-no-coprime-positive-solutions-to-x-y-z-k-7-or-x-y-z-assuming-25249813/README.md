# No coprime positive solutions to x²+y⁵=zᵏ (k ≥ 7) or x²+y³=z¹¹, assuming two unrefereed OpenAI preprints of 14 December 2026

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-16 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25249813.svg)](https://doi.org/10.5281/zenodo.25249813)

- **Read:** [fermat-catalan-exponent-two-ii.pdf](fermat-catalan-exponent-two-ii.pdf) · [web page](https://decomposition.ai/papers/fermat-catalan-exponent-two-ii/) · [Zenodo record](https://zenodo.org/records/25249813)
- **Cite:** [doi:10.5281/zenodo.25249813](https://doi.org/10.5281/zenodo.25249813) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Diophantine Equations
- **Keywords:** generalized Fermat equation, Fermat–Catalan conjecture, Beal conjecture, spectral height inequality, Belyi covers, modular curve X(Γ(2) ∩ Γ₀(3)), powerful numbers, interval arithmetic, computer-assisted proof

## Abstract

Assume Theorems 2.1, 3.1, 3.3 and Lemmas 2.2, 2.4 of the OpenAI preprint *Absolute spectral height inequalities on the projective line* (14 December 2026) and eleven local and archimedean lemmas of the OpenAI preprint *Beal's conjecture and primes of order three* (same date; Lemmas 3.1–3.3, 4.1, 4.2, 5.1–5.3, 6.3, 6.5, 7.2). Neither preprint has been peer reviewed. This is the same hypothesis as in our earlier record doi:10.5281/zenodo.25246359, which this one continues. Under it we prove the following about pairwise coprime positive integers $x, y, z$.

- **Theorem D.** $x^2 + y^3 = z^{11}$ has no solution. With published results for $k \le 12$ and the earlier record for $k \ge 13$, the only solutions of $x^2 + y^3 = z^k$ with $k \ge 7$ are $2213459^2 + 1414^3 = 65^7$, $15312283^2 + 9262^3 = 113^7$ and $13^2 + 7^3 = 2^9$.
- **Theorem E.** For every $k \ge 7$, none of $x^2 + y^5 = z^k$, $x^2 + z^k = y^5$, $y^5 + z^k = x^2$ has a solution. With published results and the earlier record, for all $j, k \ge 4$ the only solutions of $x^2 + y^j = z^k$ in any arrangement of the three terms are $2^5 + 7^2 = 3^4$ and $3^5 + 11^4 = 122^2$.
- **Theorem F.** No relation $A + B = C$ in pairwise coprime positive integers has one 2-full and two 7-full terms.

**Background.** The solutions of $x^2 + y^3 = z^{11}$ were determined under GRH by Freitas, Naskręcki and Stoll (doi:10.1112/S0010437X19007693); its GRH input also follows from OpenAI's unrefereed preprint *The extended Riemann hypothesis for Dedekind zeta functions* (11 December 2026), so under that different hypothesis $x^2 + y^3 = z^{11}$ is determined in all signs, and Theorem D gives the positive case from the spectral hypothesis instead; an unrefereed preprint of Jaswal (doi:10.5281/zenodo.23088579) claims it unconditionally. The exponents $k = 7, 8, 9, 10, 12$ were treated by Poonen, Schaefer and Stoll, Bruin, Brown, Siksek, and Bennett, Chen, Dahmen and Yazdani. For $\{2, 5, k\}$ only $k = 5, 6$ (and even $k$ under the same hypothesis, in the earlier record) were determined in peer-reviewed work or by us before; unrefereed preprints of Jaswal claim $k = 7$ (conditionally on an unrefereed thesis) and $k = 9$. Assuming inter-universal Teichmüller theory, Zhou (arXiv:2510.05448v2) reduces $(2, j, k)$ to $\min\{j, k\} \le 15$. Browning and Verzobio (arXiv:2608.24512v1) give counting bounds for sums of squarefull and higher-full numbers. Apart from that route for $k = 11$, we found no earlier proof of Theorems D, E or F (arXiv, OpenAlex, Semantic Scholar, Zenodo, GitHub including google-deepmind/formal-conjectures, and the openai/math repository, searched 15 and 16 December 2026); this is not a claim of priority.

**Method.** The spectral height inequality is applied to genus-0 Belyi covers: the degree-24 modular cover $X(\Gamma(2) \cap \Gamma_0(3)) \to X(1)$ with a new order profile for Theorem D (lowering the bound for $k = 11$ to $z \le 5053$), and a new degree-12 cover $F_{12} = 4(J - 1)/J^2$, with $J$ the Legendre-form $j$-map, together with a degree-4 cover for Theorem E. Local losses at 2 and 3 are worked out on paper and the archimedean term is bounded by interval Rouché arguments, giving explicit single-exponential bounds on the largest term. Exact searches then exclude everything below these bounds.

**Verification.** `extensions/covers_ext/certify_ext.py` certifies every identity and bound in 35-digit interval arithmetic; independent code in `extensions/verify_ext/` recomputes the bounds, recomputes the sizes of the searched ranges and tests boundary cases and mutations of the search code. The Theorem D search covers the range of 41,231,177,930,753,692 pairs $(y, z)$ with $z \le 5055$, sieving by necessary residue conditions and testing survivors in exact 256-bit arithmetic (54 minutes on 16 threads); the Theorem E searches cover 18,978,500,577,626 pairs (28 seconds); the Theorem F search covers all 358,436 seven-full numbers below $2^{95}$ (15 minutes). Each search program recovers known solutions in its self-test; a separately written search with different filter moduli confirms Theorem D for several $z$ in the range where the main sieve uses its largest modulus; mutations of the search code are detected; and `extensions/replay.sh` rebuilds the programs (also with UBSan/ASan) and reproduces every log line by line. The programs do not check the OpenAI preprints or the paper's local case analyses.

**Scope and limits.** All results are conditional on the cited OpenAI statements. Not covered: $x^2 - y^3 = z^{11}$ (bounded by $z \le 5785$ but not searched here; it follows from Freitas, Naskręcki and Stoll assuming the ERH preprint), the arrangements of $\{2, 3, k\}$ with $y^3 > z^k$, and sums of one 2-full and two 6-full numbers. The proofs have not been refereed by human experts. Text and code were produced with substantial help from AI systems; the author directed the work. Original text CC BY 4.0; original code MIT.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [fermat-catalan-exponent-two-ii.zip](fermat-catalan-exponent-two-ii.zip) | 328,340 | `0f86d579ee2bffac52d944d3817859f9` |
| [fermat-catalan-exponent-two-ii.pdf](fermat-catalan-exponent-two-ii.pdf) | 166,514 | `1c83ef5a651b88a8f2141a2dde98c73e` |

## How to cite

```bibtex
@misc{pullagurla_fermat_catalan_exponent_two_ii,
  author       = {Pullagurla, Aditya Reddy},
  title        = {No coprime positive solutions to x²+y⁵=zᵏ (k ≥ 7) or x²+y³=z¹¹, assuming two unrefereed OpenAI preprints of 14 December 2026},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25249813},
  url          = {https://doi.org/10.5281/zenodo.25249813}
}
```
