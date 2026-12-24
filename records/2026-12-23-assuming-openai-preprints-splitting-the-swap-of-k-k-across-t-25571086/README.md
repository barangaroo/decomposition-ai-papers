# Assuming OpenAI preprints, splitting the swap of kᴺ⊗kᴺ across two cuts needs total border rank above 2N for N ≥ 1,765,918

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25571086.svg)](https://doi.org/10.5281/zenodo.25571086)

- **Read:** [swap-crossing-superlinear-conditional.pdf](swap-crossing-superlinear-conditional.pdf) · [web page](https://decomposition.ai/papers/swap-crossing-superlinear-conditional/) · [Zenodo record](https://zenodo.org/records/25571086)
- **Cite:** [doi:10.5281/zenodo.25571086](https://doi.org/10.5281/zenodo.25571086) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** swap tensor, crossing rank, border rank, Naslund's crossing problem, spectral prices, asymptotic spectrum of tensors, block operators, conditional result

## Abstract

**Conditional record.** Except for one unconditional theorem and one construction, the results assume statements from two unrefereed OpenAI preprints, *Euclidean geometry in the asymptotic spectrum of tensors* (24 November 2026) and *The Tate conjecture for divisors in positive characteristic* (19 December 2026), github.com/openai/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2. They are taken as three hypotheses, stated as O1–O3 in Section 2 of the paper. For a field $k$ let $\underline{P}_k(N)$ be the least $r+R$ such that the swap of $k^N\otimes k^N$ lies in the Zariski closure of sums $P+E$ with $P$ a sum of $r$ Kronecker products and $\operatorname{rank}E\le R$ (the border form of the rank in Naslund's crossing problem). Assuming O1, $\underline{P}_k(N)\ge 2N^{\mu^*(N)}$ for every field and every integer $N\ge 6$, where $\mu^*(N)=\sqrt2-1/\log_2N-\sqrt{2\sqrt2/\log_2N-1/(\log_2N)^2}$. Hence $\underline{P}_k(N)>2N$ for every $N\ge 1,765,918$, a threshold certified in exact rational arithmetic. Unconditionally, over every field, if $\mathrm{SWAP}_N\otimes I_{a'}\otimes I_{b'}$ lies in the closure of sums $P+E$ with operator rank of $P$ at most $r$ ($1\le r\le N-1$) and $\operatorname{rank}E\le R$, then $R\ge\max_{1\le d\le\lfloor N/r\rfloor}d(N-rd)\,a'b'$ for all ancilla dimensions; for exact splittings without ancillas this is Bulgaru's Lemma 3.1 (hexagon:2612.00814v4), and the passage to the closure and the ancillas are new. Preprint, not peer reviewed.

**Background.** In the border setting the best bound valid for all $N$ known to us is $\underline{P}(N)\ge 2N-2$ (Green over $\mathbb{C}$, doi:10.5281/zenodo.24583539; Bulgaru over every field, Proposition 3.4); for exact splittings Green proved $P_K(N)\ge 2N$ for $N\ge5$ (doi:10.5281/zenodo.24524131). Growth $N^{\sqrt2+o(1)}$ follows from OpenAI's sharp crossing exponent, as stated by Peng (hexagon:2611.01470v1, Corollary 2). Assuming OpenAI's spectral plane book, Bulgaru (hexagon:2612.00814v4, Step 1 of the proof of Theorem 19.1; verification archive doi:10.5281/zenodo.25471508) proved the corresponding finite bound when both ranks are at most a common $C$. The two-wire obstruction region is due to Eriksson (doi:10.5281/zenodo.24731850, Theorem 3.1), and the vector bound for several cuts to Peng (Lemma A.1). The Hurwitz splittings ($P(N)\le 2N$ for $N\in\{1,2,4,8\}$, char $\ne 2$) follow from the polarization of Rossman and Zhu (arXiv:2512.01227v1, Lemma 3.15 and Proposition 3.16) with Hurwitz's theorem, and Theorem 8 tracks the constants in OpenAI's proof of their Lemma 2.12. Bulgaru's all-field bounds (Theorem 1.2) are stronger than our unconditional bound for most $N$ and $r$ without ancillas. Searches on 23 December 2026 covered arXiv, OpenAlex, TheoremSearch, Zenodo, Hexagon, GitHub and the pinned OpenAI sources. This is not a claim of priority.

**Method.** Place the four legs of the swap at the corners of a unit square in a Euclidean spectral plane, with two interior hubs for each summand (as in Bulgaru's placement). The resulting price envelope is concave in the rank, so Jensen's inequality bounds the sum $r+R$ rather than the larger of the two ranks; this gains a factor 2 and gives the explicit threshold. The same pricing gives the exact two-wire region for arbitrary dimension sequences (with matching integral constructions from OpenAI's shifted crossing theorem and a restriction of wires), exact multi-wire exponents for several cut families, and explicit constants, free of the characteristic, in OpenAI's quantitative obstruction to exchanging two registers by block operators. The unconditional bound uses projective elimination on a Grassmannian.

**Verification.** From the unpacked archive run `python3 verify/check.py` (also with `--base` and `--mutate`) and `python3 verify/stress.py`, with assertions enabled and the Python standard library. Each took under 0.2 s on an Apple M5 Max. The two programs share no code; they check every finite identity and inequality used in the proofs in exact arithmetic, prove $1{,}765{,}917<2^{m^*}<1{,}765{,}918$ for $m^*=2/(2\sqrt2-1-\sqrt3)$ by rational series bounds, and reject 9 corrupted claims. They do not check the prose proofs, the hypotheses taken from the OpenAI preprints, or the limiting arguments.

**Scope and limits.** If the OpenAI statements fail, the conditional results are unproved. The novelty of the main bound is narrow: a factor 2 and an explicit threshold over known asymptotics and a known finite bound for a common rank. Theorem 3 says nothing below $N=1{,}765{,}918$: whether $\underline{P}_k(N)>2N$ is undecided for $N=6,7$ and for $9\le N\le 1{,}765{,}917$. The explicit constants of Corollary 9 are stated over $\overline{\mathbb{F}}_p$, the field of the source, for every prime $p$. Naslund's paper and the Anthropic and Khoruzhii constructions are cited through later sources; Green's records were read through their descriptions. The proofs were read by AI referees and are not peer reviewed or formalized. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [swap-crossing-superlinear-conditional.pdf](swap-crossing-superlinear-conditional.pdf) | 199,280 | `b70b119230fa40294a96d8f625bb5cb1` |
| [swap-crossing-superlinear-conditional.zip](swap-crossing-superlinear-conditional.zip) | 249,076 | `087cb204c22bf77fb37b18d237cfffdc` |

## How to cite

```bibtex
@misc{pullagurla_swap_crossing_superlinear_conditional,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Assuming OpenAI preprints, splitting the swap of kᴺ⊗kᴺ across two cuts needs total border rank above 2N for N ≥ 1,765,918},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25571086},
  url          = {https://doi.org/10.5281/zenodo.25571086}
}
```
