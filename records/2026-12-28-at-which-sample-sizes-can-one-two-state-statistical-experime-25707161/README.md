# At which sample sizes can one two-state statistical experiment be more informative than another? All possible patterns for finite and bounded observations

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25707161.svg)](https://doi.org/10.5281/zenodo.25707161)

- **Read:** [sample-sizes-for-blackwell-dominance.pdf](sample-sizes-for-blackwell-dominance.pdf) · [web page](https://decomposition.ai/papers/sample-sizes-for-blackwell-dominance/) · [Zenodo record](https://zenodo.org/records/25707161)
- **Cite:** [doi:10.5281/zenodo.25707161](https://doi.org/10.5281/zenodo.25707161) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Probability and Stochastic Geometry · Comparison of Experiments
- **Keywords:** Blackwell dominance, comparison of experiments, large samples, stochastic order, convex order, majorization, tensor powers, numerical semigroups, likelihood ratio

## Abstract

Two binary statistical experiments $P$ and $Q$ observe the same unknown state, one of two. At sample size $n$, $P$ succeeds if $n$ independent observations of $P$ are at least as valuable as $n$ of $Q$ for every finite decision problem and prior (Blackwell dominance). The set $S$ of successful sizes is closed under addition. We determine every set that can occur. With finitely many signal values the possible sets are the empty set and the sets closed under addition that omit only finitely many sizes; this restriction is a known theorem of C. Zeng, reproved here. With bounded log likelihood ratios every set closed under addition occurs, for example the even sizes alone, already with smooth densities positive inside a common short interval or with countably many signal values. The same classification holds separately for sums of $n$ independent copies compared in stochastic order and in convex order. For tensor powers of probability vectors under majorization the possible sets over all dimensions are the finite-signal sets, and success at the sizes of a finite list forces success at $k$ for every pair exactly when $k$ is a nonnegative integer combination of the list. Preprint, not peer reviewed.

**Background.** Mu, Pomatto, Strack and Tamuz (Econometrica 89, 2021, arXiv:1906.02838) characterized dominance in all large samples for generic bounded binary experiments, which gives that one successful size implies all large sizes, and noted that their characterization does not remain true without genericity. Zeng (2026, doi:10.5281/zenodo.25693226) proved the equivalence for all finite binary experiments, after Badalov (figshare, 2026) for a common likelihood-ratio grid and Zhang and Zhao (2026, GitHub manuscript) for finite positive ratios, and realized additive sets with noncommuting quantum experiments (doi:10.5281/zenodo.25693247), using the same encoding of sizes as sums of generators and zero. Aubrun and Nechita (Ann. Inst. H. Poincaré Probab. Statist. 45, 2009) gave sums whose successful sizes in stochastic order are the even numbers and all numbers from 9 on, and used separated scales to build a pair failing at every size; Leung and Smolin (arXiv:quant-ph/0103158) showed that conversion of $k$ copies need not give conversion of more. We found no earlier classification of the possible sets of successful sizes for classical experiments or the two orders on sums (arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH Open, TheoremSearch, Zenodo, DataCite, GitHub and the web, searched 28 December 2026). This is not a claim of priority.

**Method.** Repetition turns products of likelihood ratios into sums. Put probability weight $t^{g}$ at offset $1-g$ for each generator $g$ and weight $1$ at offset $1$: a sum of $n$ offsets vanishes exactly when $n$ is a sum of generators, and powers of the small parameter $t$ make a missed zero a strict loss, while a distant atom restores the required mean (the same sumset encoding appears in Zeng's quantum construction). Infinitely many failures survive by placing successive blocks at separated scales on a bounded interval, as in a construction of Aubrun and Nechita.

**Example.** $P$ with rows $(8,32,5)/45$ and $(1,16,10)/27$ and $Q$ with rows $(8,7)/15$ and $(2,7)/9$ succeed exactly at $n=2$, $4$ and every $n\ge6$. Three reports against two suffice to obtain exactly the multiples of any $g\ge2$ through any finite horizon, and these alphabet sizes are minimal.

**Verification.** Five standard-library Python programs in exact arithmetic run in under 60 seconds on an Apple Silicon Mac. Two independently written programs confirm 300 comparisons of the finite construction in the three comparisons and recompute the example; a stress file makes deliberately wrong runs fail and checks an exact two-scale instance; a diagnostic program realizes all 27 additive patterns within sizes 1 to 7 (1,512 checks).

**Scope and limits.** The result classifies which sets of sizes can occur. A complete test for a given pair of continuous laws with oscillating behaviour near a tied extreme is not given; a sufficient criterion covers separated first signs. The finite restriction is due to Zeng. The proofs were checked by AI referees, not peer reviewed or formalised.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [sample-sizes-for-blackwell-dominance.pdf](sample-sizes-for-blackwell-dominance.pdf) | 185,196 | `0e3baacc19c678a19f20611843f8f5e5` |
| [sample-sizes-for-blackwell-dominance.zip](sample-sizes-for-blackwell-dominance.zip) | 303,626 | `244713b1c0ea163f04b9c834ea4affd9` |

## How to cite

```bibtex
@misc{pullagurla_sample_sizes_for_blackwell_dominance,
  author       = {Pullagurla, Aditya Reddy},
  title        = {At which sample sizes can one two-state statistical experiment be more informative than another? All possible patterns for finite and bounded observations},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25707161},
  url          = {https://doi.org/10.5281/zenodo.25707161}
}
```
