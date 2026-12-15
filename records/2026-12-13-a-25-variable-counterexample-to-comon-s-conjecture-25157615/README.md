# A 25-variable counterexample to Comon's conjecture

**DOI:** [10.5281/zenodo.25157615](https://doi.org/10.5281/zenodo.25157615)  
**Zenodo record:** https://zenodo.org/records/25157615  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-13  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [smaller-comon.zip](smaller-comon.zip) (189,432 bytes, md5 `30b4dc3087ac70e62481fc7eefaa96b0`)
- [smaller-comon.pdf](smaller-comon.pdf) (149,856 bytes, md5 `7fe4870e23cf4c1b2f613dbf91422d83`)

## Description

A symmetric tensor in $25$ variables has ordinary rank $52$ and weighted symmetric rank $53$ over every field of characteristic different from two. For the direct sum of $r$ copies of this tensor and $s$ copies of Lovitz's $27$-variable tensor, where $r,s$ are nonnegative integers with $r+s>0$, the ranks are $52r+55s$ and $53r+56s$. For each integer $c\ge0$, the minimum length of an irredundant weighted cube expression spanning a prescribed extension by $c$ dimensions is $53r+56s+3c$. Preprint, not peer reviewed.

Background. Lovitz (arXiv:2609.28292v1) gave the $27$-variable example. Li (arXiv:2610.01660v1) computed ordinary rank for all its direct sums and symmetric rank through three copies over the reals and complexes. Earlier work on prescribed spans is in doi:10.5281/zenodo.24864802. Searches on 13 December 2026 included arXiv, OpenAlex citers and later works, Zenodo, GitHub and the web. No priority is claimed.

Method. We use Shitov's symmetric adjoin method and change the intersection of the two grids in Lovitz's construction. The proof groups the projected squares of arbitrary summands and bounds the overlaps between the spans of their square roots.

Verification. Run python3 verify/check.py and python3 verify/stress.py from the unpacked archive. Each took under two seconds on an Apple M5 Max. Lean 4.34.1 with the pinned mathlib revision checks two local exclusions. The statements are type-checked in Challenge.lean and use only propext, Classical.choice and Quot.sound. The archive gives exact replay commands.

Scope and limits. The minimum of $25$ applies within the specified two-grid family over algebraically closed fields of characteristic different from two and three. The rank and minimum theorems are proved on paper. The original code is MIT licensed. AI checks do not replace peer review.
