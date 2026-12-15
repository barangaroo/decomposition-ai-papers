# Exact minimal extension degrees of binary and ternary reverse multiplication-friendly embeddings for small k

**DOI:** [10.5281/zenodo.24612510](https://doi.org/10.5281/zenodo.24612510)  
**Zenodo record:** https://zenodo.org/records/24612510  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-28  
**Version:** v2  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [rmfe-exact-small-tables.pdf](rmfe-exact-small-tables.pdf) (115,178 bytes, md5 `c79c9bfcfe8b5cece50cc93aa9060848`)
- [rmfe-exact-small-tables-v2.zip](rmfe-exact-small-tables-v2.zip) (232,972 bytes, md5 `21fedc083f9d54e6b3b3106786e224ca`)

## Description

A $(k,m)_q$ reverse multiplication-friendly embedding (RMFE) packs $k$ parallel multiplications in $\mathbb{F}_q$ into one multiplication in $\mathbb{F}_{q^m}$ to amortise secure computation; binary RMFEs are used in Boolean MPC protocols. Let $m_{\min,q}(k)$ be the least $m$ for which one exists.
- $m_{\min,2}(k)=3,5,8,10,13$ for $k=2,\dots,6$, and $m_{\min,3}(k)=3,5,7,10,12$ for $k=2,\dots,6$.
- No $(6,12)_2$-RMFE and no $(7,14)_2$-RMFE exists. So over $\mathbb{F}_2$ rate $1/2$ is attained for $k\le 5$ and is impossible for $k=6$ and $k=7$; $m_{\min,2}(7)\in\{15,16\}$ and $16\le m_{\min,2}(8)\le 19$.
- Explicit, directly verified $(6,13)_2$, $(7,16)_2$ and $(8,19)_2$ embeddings (encoder vectors and decoder maps included). For example $(7,16)_2$ packs seven bit-multiplications into one $\mathbb{F}_{2^{16}}$ multiplication, where concatenating two RMFEs gives at most $(4,16)_2$.
- Two short structural facts with hand proofs: the image of an RMFE has trivial multiplicative stabiliser, and $\dim U^2=2k-1$ forces $k\le q+1$ (so $m_{\min,q}(k)\ge 2k$ for $k\ge q+2$).
The two nonexistence results are computer-assisted. Each was obtained by two exhaustive searches that use different decompositions of the search space, different field polynomials and independently written code. For $(7,14)_2$ these are one GPU run ($52{,}565{,}260{,}933$ triples) and one CPU run ($8{,}060{,}351{,}400$ candidate subspaces); the paper states exactly what is checked how. All arithmetic is exact.
In all ten cases where the minimum is determined, it equals $2k+g_q(k)-1$, where $g_q(k)$ is the least genus of a curve over $\mathbb{F}_q$ with at least $k$ rational points. This is an observation, not a theorem; whether a $(7,15)_2$-RMFE exists, and whether rate $1/2$ is impossible over $\mathbb{F}_2$ for all $k\ge 6$, are open.
What this does not show: $m_{\min,2}(7)$ and $m_{\min,2}(8)$ are not determined; the values for $k\le 5$ over $\mathbb{F}_2$ follow from known constructions and are not new; the $(7,14)_2$ result rests on exactly two runs, one of which needs an NVIDIA GPU to repeat.
How to verify: run sh run_all.sh in the zip (Python 3 standard library and a C++20 compiler; 84 s on an Apple M5 Max); sh run_all.sh full also repeats the $(7,14)_2$ Method B search (about 12 minutes with 16 threads).
Changes in v2 (paper only; witnesses, programs, notes and logs unchanged): added the sections "How to verify" and "What this paper does not show", shortened the abstract, and reworded phrases that overstated a step.
Files: the paper (PDF) and a zip with the LaTeX source, all 25 witnesses, two witness verifiers (Python and C++), the search programs for both methods, a script that re-runs everything that fits on a laptop, logs, and unedited working notes (the paper is authoritative where they differ).
