# Exact bilinear complexity of ℤ[ζ₁₂], 𝔽₂[x]/(x⁶ − 1) and (ℤ/4ℤ)[x]/(x⁶ ± 1)

**DOI:** [10.5281/zenodo.24561113](https://doi.org/10.5281/zenodo.24561113)  
**Zenodo record:** https://zenodo.org/records/24561113  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-26  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [cyclotomic-x6-phi12-exact-ranks-paper.pdf](cyclotomic-x6-phi12-exact-ranks-paper.pdf) (76,390 bytes, md5 `08730cfed39296b0419f94a823e49911`)
- [cyclotomic-x6-phi12-exact-ranks-certificates.zip](cyclotomic-x6-phi12-exact-ranks-certificates.zip) (101,118 bytes, md5 `2cedfec2df420570fe755cbaab869adf`)

## Description

We determine the exact bilinear complexity (tensor rank of multiplication) of several small rings.
- $R_{\mathbb{Z}}(\mathbb{Z}[\zeta_{12}])=R_{\mathbb{Z}/4\mathbb{Z}}((\mathbb{Z}/4\mathbb{Z})[x]/(x^4-x^2+1))=R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4+x^2+1))=9$, while the rank over $\mathbb{F}_3$ is $8$ and the rank over $\mathbb{Q}$ is $6$.
- $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^6-1))=R_{\mathbb{Z}/4\mathbb{Z}}((\mathbb{Z}/4\mathbb{Z})[x]/(x^6\pm 1))=12$. This settles the entry $[11,12]$ for the cyclic algebra $C_6$ over $\mathbb{F}_2$ in Wang, arXiv:2603.07280v11, Table 5.
- $R_{\mathbb{Z}}(\mathbb{Z}[y]/(y^3+1))=5$.
- Upper bounds with explicit schemes: $R_{\mathbb{Z}}(\mathbb{Z}[x]/(x^6+1))\le 15$ and $R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^6+1))\le 14$.
- A mod-$4$ lifting obstruction, certified by Farkas dual vectors, for $400$ rank-$22$ schemes of $\mathbb{F}_2[x]/(x^8+1)$; this is a statement about those schemes, not a lower bound for $(\mathbb{Z}/4\mathbb{Z})[x]/(x^8+1)$.
The lower bound $9$ is a complete enumeration over $\mathbb{F}_2$. The value $12$ follows from the decomposition $\mathbb{F}_2[x]/(x^6-1)\cong\mathbb{F}_2[u]/(u^2)\oplus\mathbb{F}_2[x]/(x^4+x^2+1)$ and a substitution lemma, a special case of the direct sum theorem of Ja'Ja' and Takche.
Every claim is checked by two programs that share no code (C++20 and Python 3 standard library), with positive controls and tamper tests. The archive contains the paper, the programs, the schemes, reference logs and SHA-256 checksums; sh verify/run_all.sh reruns everything in about two minutes.
