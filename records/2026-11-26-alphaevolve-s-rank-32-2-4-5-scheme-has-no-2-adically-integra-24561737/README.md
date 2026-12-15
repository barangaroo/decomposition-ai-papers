# AlphaEvolve's rank-32 ⟨2,4,5⟩ scheme has no 2-adically integral equivalent: an independent exact verification

**DOI:** [10.5281/zenodo.24561737](https://doi.org/10.5281/zenodo.24561737)  
**Zenodo record:** https://zenodo.org/records/24561737  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-26  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [alphaevolve-245-2adic-obstruction-paper.pdf](alphaevolve-245-2adic-obstruction-paper.pdf) (75,135 bytes, md5 `c3f6717edd9a927e7441e39f65f01d43`)
- [alphaevolve-245-2adic-obstruction-certificates.zip](alphaevolve-245-2adic-obstruction-certificates.zip) (87,669 bytes, md5 `8bbead4fc3a34fdc5935f7f38213fe56`)

## Description

AlphaEvolve found a rank-$32$ algorithm for multiplying a $2\times 4$ by a $4\times 5$ matrix with coefficients in $\tfrac12\mathbb{Z}$; the best known rank with integer coefficients is $33$.
Prior work. Moran, Schwartz and Yuan (arXiv:2602.13171) showed that non-integral traces of products of the matrices of a scheme rule out an integer scheme in its de Groote orbit, and state this for a rank-$32$ $\langle 2,4,5\rangle$ scheme over $\mathbb{Z}[1/2]$. The main conclusion here should be credited to them.
This record is an independent, machine-checked verification for the scheme published by AlphaEvolve, in a slightly more general form. Using three two-term trace invariants $T_1,T_2,T_3$ that are unchanged by the de Groote action and by rescaling of terms, we show that no scheme in the de Groote orbit of AlphaEvolve's scheme over any algebraic extension $K$ of $\mathbb{Q}_2$ has all entries in the valuation ring $\mathcal{O}_K$: $T_1(0,11)=1/4$, and $80$ of the $496$ pairs of terms have $T_1$ of negative $2$-adic valuation.
Two programs that share no code (Python 3 standard library with exact fractions, and C++20 with integer arithmetic) check the $1600$ Brent equations and all invariants, with a Strassen control and tamper tests. The paper also reports an exploratory flip-graph search around the scheme; that part is reported from logs and is not covered by the verifiers. Whether some other orbit contains a rank-$32$ scheme over $\mathbb{Z}$ remains open.
The archive contains the paper, the scheme in exact rational form (extracted from the AlphaEvolve results repository), both verifiers, reference logs and SHA-256 checksums; sh verify/run_all.sh reruns everything in seconds.
