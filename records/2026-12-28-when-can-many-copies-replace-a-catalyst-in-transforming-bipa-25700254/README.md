# When can many copies replace a catalyst in transforming bipartite pure entangled states? An exact criterion for every finite-dimensional target

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25700254.svg)](https://doi.org/10.5281/zenodo.25700254)

- **Read:** [many-copies-versus-entanglement-catalysts.pdf](many-copies-versus-entanglement-catalysts.pdf) · [web page](https://decomposition.ai/papers/many-copies-versus-entanglement-catalysts/) · [Zenodo record](https://zenodo.org/records/25700254)
- **Cite:** [doi:10.5281/zenodo.25700254](https://doi.org/10.5281/zenodo.25700254) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** entanglement catalysis, multiple-copy transformation, majorization, trumping, bipartite pure states, LOCC, quantum information theory, tensor powers

## Abstract

Let $y$ be a probability vector of finite length $d$, the Schmidt probabilities of a bipartite pure target state, with repeated entries and zeros allowed. Write $T(y)$ for the inputs $x$ of the same length $d$ with $x\otimes c\prec y\otimes c$ for some catalyst $c$, and $M(y)$ for the inputs with $x^{\otimes n}\prec y^{\otimes n}$ for some number $n$ of copies. We prove that $T(y)=M(y)$ if and only if none of at most $d(d-1)$ explicit two-level lists built from $y$ passes a test made of two strict comparisons of extreme entries and strict sign conditions on a difference of power sums in one real exponent. When the sets coincide, every catalytically reachable input is reachable with every sufficiently large number of copies; when they differ, a witness is obtained by replacing one block of $y$ with a list of two distinct values. This answers the question of Duan, Feng, Li and Ying (Phys. Rev. A 71, 042319, 2005, Section V) of which targets allow catalysis to be replaced by multiple-copy processing. Preprint, not peer reviewed.

**Background.** By Nielsen's theorem, exact deterministic conversion of bipartite pure states by local operations and classical communication is decided by majorization. Duan, Feng, Li and Ying showed $M(y)\subseteq T(y)$; Feng, Duan and Ying (Phys. Rev. A 74, 042312, 2006) gave sufficient conditions for $M(y)\ne T(y)$; Turgut and Klimesh characterized catalytic majorization; Farooq, Fritz, Haapasalo and Tomamichel (arXiv:2301.07353) proved eventual majorization under strict power-sum and entropy inequalities together with strict comparisons of the extreme entries. We found no earlier characterization of the targets with $T(y)=M(y)$ (arXiv, OpenAlex, Semantic Scholar and OpenCitations including citing works, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, GitHub and the web, searched 28 December 2026). This is not a claim of priority.

**Method.** Strict moment inequalities control the tensor powers at thresholds away from the extremes. Near a tied largest or smallest entry, an exact convolution identity shows that the deficit at the first product thresholds is a positive multiple of the one-copy deficit on an explicit window, and a counting argument shows that positivity on that window controls all nearby thresholds. Flattening one block to two levels turns any failure into a strict obstruction.

**Example.** For $y_a\propto(a,50,25,25,1)$ the two sets coincide for integers $50\le a\le71$ and differ for $a\ge72$. For $x_a\propto(a,39,39,12,11)$ and real $a\ge50$, the catalyst $(3,2)/5$ always works and one copy fails; two copies work exactly for $1167/22\le a\le2500/31$, and each $n\ge3$ exactly for $a\le625/7$, so three copies work at $a=89$ and no number of copies works at $a=90$. The dimension matters: in unnormalized weights the sets coincide for $y=(20,10,5,5)$, but after appending a zero the input $(20,8,8,2,2)$ is reachable with the catalyst $(3,2)$ and with no number of copies. This pair also contradicts an equivalence stated by Lipka-Bartosik and Korzekwa (Phys. Rev. A 111, 022440, 2025, Section III.A) for inputs of larger Schmidt rank.

**Verification.** Three standard-library Python programs in exact integer and rational arithmetic run in under 30 seconds on an Apple Silicon Mac. Two independently written programs check the identity at the tied extreme, the conversions on a grid of exact parameters including both sides of each cutoff, and the integer power table; a stress file makes 8 deliberately wrong runs fail, checks the identity at two thresholds for every eligible tied end of small five-entry lists, and checks the padded-target example.

**Scope and limits.** Exact deterministic conversion with input and output of the same fixed length and catalysts returned unchanged. The criterion involves one real exponent; no general exact decision algorithm for its signs is given. Deciding multiple-copy conversion for one prescribed pair is not addressed. The proofs were checked by AI referees, not peer reviewed or formalised.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [many-copies-versus-entanglement-catalysts.pdf](many-copies-versus-entanglement-catalysts.pdf) | 160,889 | `cfc2e8056530df90aab533cc537c87a5` |
| [many-copies-versus-entanglement-catalysts.zip](many-copies-versus-entanglement-catalysts.zip) | 221,760 | `18d9b124073cca10900f3e608f5e88a7` |

## How to cite

```bibtex
@misc{pullagurla_many_copies_versus_entanglement_catalysts,
  author       = {Pullagurla, Aditya Reddy},
  title        = {When can many copies replace a catalyst in transforming bipartite pure entangled states? An exact criterion for every finite-dimensional target},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25700254},
  url          = {https://doi.org/10.5281/zenodo.25700254}
}
```
