# Three squarefull numbers close together: the least common difference is 24 and the least spread is 5, assuming two unrefereed OpenAI preprints

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25557892.svg)](https://doi.org/10.5281/zenodo.25557892)

- **Read:** [powerful-triples-least-step-and-spread.pdf](powerful-triples-least-step-and-spread.pdf) · [web page](https://decomposition.ai/papers/powerful-triples-least-step-and-spread/) · [Zenodo record](https://zenodo.org/records/25557892)
- **Cite:** [doi:10.5281/zenodo.25557892](https://doi.org/10.5281/zenodo.25557892) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Number Theory · Diophantine Equations
- **Keywords:** powerful numbers, squarefull numbers, arithmetic progressions, Erdős–Mollin–Walsh conjecture, Erdős problem 364, height inequalities, conditional result, computer-assisted proof

## Abstract

**Conditional record.** A positive integer is squarefull (also called power­ful) if every prime dividing it divides it at least twice ($1$ counts). Assuming statements of two unrefereed OpenAI preprints of 14 December 2026, *Absolute spectral height inequalities on the projective line* [AS] and *The Erdős–Mollin–Walsh conjecture and gaps in power­ful progressions* [EMW] (listed in Section 1.2 and quoted in Appendix A of the paper; where an argument of these preprints is reused outside a statement's literal hypotheses, the paper says so and repeats it), we prove: (1) if $n-d$, $n$, $n+d$ are squarefull with $n>d\ge1$, then $d\ge24$, with equality only for $1,25,49$; (2) if $A<B<C$ are squarefull, then $C-A\ge5$, with equality only for $4,8,9$, so five consecutive positive integers never contain three squarefull numbers. Nothing here is proved unconditionally. Computer-assisted; preprint, not peer reviewed.

**Background.** [EMW, Theorem 1.1] (unrefereed) proves $d\ge3$, that is, no three consecutive squarefull integers (a conjecture of Erdős and of Mollin and Walsh, as recorded in [EMW]) and no squarefull progression of step two. A Lean formalization of the case $d=1$ is claimed in a public repository (dawncx0825/JSP-000300-Lean) and proposed in formal-conjectures issue #11183. Chan (J. Integer Seq. 2023) and Bajpai, Bennett and Chan (Int. J. Number Theory 2024) study the size of the common difference asymptotically, partly under the abc conjecture; Bajpai, Bennett and Chan (§7) also write that they suspect, after computation, that the least common difference is $24$, which our first result proves under the stated hypothesis. Erdős problem #364 asks whether three consecutive squarefull integers exist, and its strong form asks for $c>0$ with $n_{k+2}-n_k>n_k^c$; three public repositories claim Lean proofs of the strong form without a numerical constant, so they do not give the least value of $n_{k+2}-n_k$, which is $5$ by our second result. We found no earlier proof of either exact value, and no earlier statement of the least spread $5$ (arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo, GitHub including google-deepmind/formal-conjectures, and openai/math, searched on 23 December 2026; OpenAlex and zbMATH Open queries partly failed through rate limits and timeouts and were supplemented by web, GitHub and erdosproblems.com searches; the search log is in the archive). This is not a claim of priority.

**Method.** For a hypothetical triple we form a twelfth root of a quadratic unit built from the triple, a nonrational point of the projective line whose height is about $\frac1{12}\log N$, and apply the spectral height inequality of [AS, §10] with the local estimates of [EMW, §15] at the primes dividing $N$. This bounds $Nk^3$ by at most $2^{135}$, where $k$ is the product of the primes dividing $N$ to odd order. The remaining range is searched exactly: by the two quadratic lattices of [EMW, §16] for small squarefree parts and by direct enumeration for large ones, each by two independent programs. Every candidate other than $1,25,49$ and $4,8,9$ is excluded by a prime that divides one term exactly once, with a recursive primality certificate.

**Verification.** All constants of the height bounds are evaluated in rational arithmetic by two different integration schemes. The finite exclusions were run by two independent C++ programs per range, compiled with undefined-behaviour traps, which agree on their candidate lists (344, 70 and 75 labels); certificates are checked by Python programs that refuse to run under `python -O`; stress files compare with direct generation on small ranges and reject corrupted inputs. Commands, expected output and run times (an Apple M5 Max) are in Section 6 of the paper and in the archive's `logs/`.

**Scope and limits.** The statements of [AS] and [EMW] listed and quoted in the paper are assumed and were not checked; if one fails, the theorems are unproved, while the finite computations remain valid for the ranges searched. The height comparisons and local estimates are proved on paper and were checked by AI referees, not by a human expert, and are not formalized in Lean. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [powerful-triples-least-step-and-spread.pdf](powerful-triples-least-step-and-spread.pdf) | 270,358 | `0b7408ad523e80a71abbaeb046259559` |
| [powerful-triples-least-step-and-spread.zip](powerful-triples-least-step-and-spread.zip) | 563,793 | `9951ca2dbd6b458e240e12eddddb720e` |

## How to cite

```bibtex
@misc{pullagurla_powerful_triples_least_step_and_spread,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Three squarefull numbers close together: the least common difference is 24 and the least spread is 5, assuming two unrefereed OpenAI preprints},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25557892},
  url          = {https://doi.org/10.5281/zenodo.25557892}
}
```
