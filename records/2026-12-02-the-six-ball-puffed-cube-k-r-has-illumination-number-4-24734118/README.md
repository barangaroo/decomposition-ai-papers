# The six-ball puffed cube K_R ⊂ ℝ³ has illumination number 4

**DOI:** [10.5281/zenodo.24734118](https://doi.org/10.5281/zenodo.24734118)  
**Zenodo record:** https://zenodo.org/records/24734118  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-12-02  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [illumination-3d-puffed-cube.pdf](illumination-3d-puffed-cube.pdf) (85,788 bytes, md5 `72a98beaaf70e07790fb7f4b14e01251`)
- [illumination-3d-puffed-cube-v1.zip](illumination-3d-puffed-cube-v1.zip) (103,719 bytes, md5 `4d7369b8730423835e9f85ab4bf065f3`)

## Description

For $R>1$ let $K_R \subset \mathbb{R}^3$ be the intersection of the six closed balls $B(\pm(R-1)e_i, R)$, $i=1,2,3$. We show that $c(K_R)=4$ for every $R>1$, where $c$ is the illumination number: the directions $(-1,0,-\tfrac12)$, $(1,0,-\tfrac12)$, $(0,-1,\tfrac12)$, $(0,1,\tfrac12)$ illuminate $K_R$, and $c(K) \ge 4$ holds for every convex body $K \subset \mathbb{R}^3$. The same argument applies to every intersection of the six balls $B(\pm m e_i, R)$ with $0
- Proof. A short case analysis (Section 2 of the note): at a boundary point $x$ the active spheres are exactly those with $s\,x_i = \|x\|_\infty$, and one of the four directions makes a negative inner product with every active outer normal.
- Exact check. verify/verify.py (Python standard library, rational arithmetic) checks the theorem without the case analysis: it reduces it to $846$ systems of linear inequalities over $26$ possible active sets and shows each infeasible by Fourier–Motzkin elimination over $\mathbb{Q}$, for all $0<m<R$ at once. Two negative controls are rejected.
- Floating-point sanity check (not a proof): $88{,}020$ sampled boundary points for each of $9$ values of $R$ from $1.05$ to $1000$, all illuminated.
How to verify: python3 verify/verify.py (about $1$ s, no packages); expected last line ALL CHECKS PASSED. The archive also contains a log of this run from a fresh unpacking.
Context and limits. The result is modest. For $R<1.6899$ it already follows from the standard regular-simplex argument (the widest normal cones of $K_R$ have angular radius below $\arcsin(1/3)$ there), so the part not covered by that argument is $R \ge 1.6899$. For $1<R\le 2$, $K_R/R$ is a ball-polyhedron $B[X]$ with $\operatorname{diam} X \le 1$, so this answers Problem 11.7 of Bezdek–Lángi–Naszódi–Papez (2007), which is open, for this one symmetric family only. Sun–Vritsiou give $c(K_R)\le 6$ (1-symmetric bodies), Livshyts–Tikhomirov give $c \le 7$ for non-parallelotopes near the cube. The note says nothing about the equality case $c(K)=8$ of the Hadwiger–Boltyanski conjecture, and it makes no claim about the exact minimum illumination margin of $K_R$. We found no source that states $c(K_R)=4$ (web, arXiv and GitHub search, 2 December 2026). The proof has not been refereed outside the lab.
