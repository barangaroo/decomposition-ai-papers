# Colorings of ℝᵈ, d = 4, …, 7, avoiding a forbidden interval of distances

**DOI:** [10.5281/zenodo.24526911](https://doi.org/10.5281/zenodo.24526911)  
**Zenodo record:** https://zenodo.org/records/24526911  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-25  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [forbidden-interval-colorings-4-7-certificates-and-verifiers.zip](forbidden-interval-colorings-4-7-certificates-and-verifiers.zip) (211,034 bytes, md5 `d233d7eb5a7d756458a18ae05ed0bd3e`)
- [forbidden-interval-colorings-4-7-paper.pdf](forbidden-interval-colorings-4-7-paper.pdf) (84,228 bytes, md5 `50b16c5e31161a051a733aa182c44abe`)

## Description

Let $\chi(\mathbb{R}^d,[1,\ell])$ be the least number of colors needed to color $\mathbb{R}^d$ so that no two points of the same color are at a distance in $[1,\ell]$. We give explicit lattice colorings showing $\chi(\mathbb{R}^d,[1,\ell]) \le k$ for $d=4,5,6,7$ and $\ell \in \{3/2, 2, 3\}$:

$d=4$: $112$, $237$, $750$; $\;d=5$: $405$, $999$, $4352$; $\;d=6$: $1458$, $4050$, $24576$; $\;d=7$: $2\cdot 3^7$, $4^7$, $2\cdot 5^7$ (for $\ell = 3/2, 2, 3$ respectively).

As far as we know, no explicit bounds for these values of $\ell$ have been published in these dimensions; the explicit bounds we found for $d=4,\dots,7$ (Ivanov–Glushkova, arXiv:2609.20436) require $\ell < 1.081$. Each coloring is a Voronoi-cell coloring of a lattice by the cosets of a sublattice, and is checked in exact rational arithmetic by two independently written verifiers that use only the Python standard library.

Files:

• forbidden-interval-colorings-4-7-paper.pdf — the paper (3 pages).

• forbidden-interval-colorings-4-7-certificates-and-verifiers.zip — the certificates (data/), the independent verifier (verify/indep_interval_verify.py) with its separating-vector hints (verify/hints/), the verifier from the search (verify/search_verifiers/verify_chi.py), the outputs of both verifiers (logs/), and the LaTeX source.

The colorings were found by an AI-assisted computer search; correctness rests only on the certificates. Code in the zip is MIT-licensed. Companion record: lattice coverings and packing–coverings, doi:10.5281/zenodo.24526902.
