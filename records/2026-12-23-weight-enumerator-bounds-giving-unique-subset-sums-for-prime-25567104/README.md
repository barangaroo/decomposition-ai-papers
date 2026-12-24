# Weight-enumerator bounds giving unique subset sums for prime-field matrices of large dual distance, with a first-moment method for odd-cycle strong powers (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25567104.svg)](https://doi.org/10.5281/zenodo.25567104)

- **Read:** [unique-sum-weight-enumerator-certificates.pdf](unique-sum-weight-enumerator-certificates.pdf) · [web page](https://decomposition.ai/papers/unique-sum-weight-enumerator-certificates/) · [Zenodo record](https://zenodo.org/records/25567104)
- **Cite:** [doi:10.5281/zenodo.25567104](https://doi.org/10.5281/zenodo.25567104) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Polynomial Interpolation & Codes
- **Keywords:** Alon-Jaeger-Tarsi conjecture, group ring, unique sums, weight enumerator, MacWilliams identities, Delsarte linear programming, Krawtchouk polynomials, MDS codes, strong products of graphs, odd cycles, independent sets

## Abstract

For a prime $p$ and $M\in\mathrm{GL}_n(\mathbb{F}_p)$ with rows $a_i$, let $K(M)=\{(-M^{\top}v,v)\}$ and $K^\perp(M)=\{(x,Mx)\}$ in $\mathbb{F}_p^{2n}$, and $P(M)=\prod_i(1-g^{e_i})\prod_i(1-g^{a_i})\in\mathbb{F}_p[\mathbb{F}_p^n]$. If $W_{K(M)}(1/(p-1))<2$, some rescaled subset-sum multiset has an element of multiplicity one, and then $P(M)\neq0$, which by Nagy and Pach implies the Alon–Jaeger–Tarsi property for $M$ ($p>3$). **Theorem 4.** For every prime $p\ge5$, every $[2n,n]_p$ code $K$ with $d_{\min}(K^\perp)\ge p$ satisfies $W_K(1/(p-1))<2$ if $n\in\{p,p+1\}$ and $d_{\min}(K)\ge3$, or if $p\le n\le\lfloor 3p/2\rfloor$ and $d_{\min}(K)\ge p$. **Theorem 6** (computer-assisted): seven exact Delsarte–Krawtchouk certificates (up to $n=8$ for $p=5$ and $n=12$ for $p=7$, under stronger distance hypotheses), and the bound for all $31$ monomial classes of $[12,6,6]_5$ codes. **Lemma 2** is a splitting lemma for products $\prod(1-g^{v})$ that proves $d_{\min}(K^\perp(M))\ge p$ for a minimal-dimension $M$ with $P(M)=0$. A second part gives an exact first-moment identity over monomial scalings for independent sets in strong powers of odd cycles, a parity form of Markov's inequality, the lower bound $W_C(x)\ge W_{\mathrm{MDS}}(x)$ (no novelty claimed), and an exhaustive count: $1008$ of the $1296$ scalings of a $[5,2,4]_7$ code meet the parity bound $7/9$ exactly. Preprint, not peer reviewed.

**Background.** Yu (J. Combin. Theory Ser. A 1999, doi:10.1006/jcta.1998.2904) proved the Alon–Jaeger–Tarsi conjecture over $\mathbb{F}_p$ for $n<2^{p-2}$, and his permanent-rank theorem already gives $P(M)\neq0$ in that range; an unrefereed preprint of Zeng, Liu and Ratnavelu (doi:10.20944/preprints202608.1194.v1) claims a proof of the conjecture for every $n\le2^{p-2}$ ($p\ge5$); Nagy and Pach (arXiv:2107.03956v1) proved the conjecture for $61<p\ne79$. Our bounds give $P(M)\neq0$ only for $n\le p+1$, and we claim no new case of the conjecture. The energy criterion and the distance bound for a minimal zero appeared in our record doi:10.5281/zenodo.24887229. Abdel-Ghaffar (doi:10.1109/18.623147) and Ashikhmin–Barg (doi:10.1109/18.748994) proved lower bounds on undetected-error probability; we expect that the lower bound of Proposition 9, of a known type, is contained in that literature, and make no novelty claim for it. None of the explicit independent sets improves a known bound; for $C_7^{\boxtimes5}$ the comparison is $343$ against $367$ (Polak–Schrijver, doi:10.1016/j.ipl.2018.11.006). We searched arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo and GitHub on 23 December 2026; this is not a claim of priority.

**Method.** A degree-$(p-1)$ polynomial that majorises $(p-1)^{-w}$ on the possible weights is averaged against the weight distribution with the MacWilliams identities (the code is an orthogonal array of strength $p-1$). The census uses the classification of $[12,6,\ge6]_5$ codes in our record doi:10.5281/zenodo.24553239.

**Verification.** Two separately written exact programs (Python standard library; C++17 with its own big integers) check every finite claim: the $89$ binomial-majorant bounds, the two Newton majorants, the seven dual certificates, the $31$ codes by full enumeration, the eleven coset unions and the count $1008$. A stress file recomputes the values by other routes and requires both programs to reject 18 corrupted certificate sets. Commands: `cd verify; clang++ -O2 -std=c++17 check_cpp.cpp -o check_cpp && ./check_cpp ../certs; python3 check.py; python3 stress.py` (about 6 s, 1 s and 50 s on an Apple M5 Max).

**Scope and limits.** The proofs of the lemmas and theorems are on paper and were checked by AI referees, not by a human specialist. Theorem 6(b) relies on the cited classification. The papers of Abdel-Ghaffar and Ashikhmin–Barg were read only in their abstracts. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [unique-sum-weight-enumerator-certificates.pdf](unique-sum-weight-enumerator-certificates.pdf) | 149,932 | `315b7c185adc3ad0143ad78894c76087` |
| [unique-sum-weight-enumerator-certificates.zip](unique-sum-weight-enumerator-certificates.zip) | 225,527 | `949a96e72a76f4a36dabb26133edce10` |

## How to cite

```bibtex
@misc{pullagurla_unique_sum_weight_enumerator_certificates,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Weight-enumerator bounds giving unique subset sums for prime-field matrices of large dual distance, with a first-moment method for odd-cycle strong powers (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25567104},
  url          = {https://doi.org/10.5281/zenodo.25567104}
}
```
