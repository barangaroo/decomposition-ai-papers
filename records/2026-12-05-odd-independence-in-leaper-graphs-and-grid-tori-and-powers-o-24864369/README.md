# Odd independence in leaper graphs and grid tori, and powers of rectangular bishop graphs

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864369.svg)](https://doi.org/10.5281/zenodo.24864369)

- **Read:** [odd-independence-leapers-bishop-powers.pdf](odd-independence-leapers-bishop-powers.pdf) · [web page](https://decomposition.ai/papers/odd-independence-leapers-bishop-powers/) · [Zenodo record](https://zenodo.org/records/24864369)
- **Cite:** [doi:10.5281/zenodo.24864369](https://doi.org/10.5281/zenodo.24864369) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Extremal Combinatorics
- **Keywords:** odd independence, odd independent set, leaper graph, knight graph, bishop graph, graph powers, distance colouring, grid torus, chessboard graphs

## Abstract

We prove three results on odd independence and related packing problems for grid-like and chessboard graphs, related to questions of Caro, Petruševski, Škrekovski and Tuza (arXiv:2510.01897). (1) For all distinct positive integers $a,b$, the $(a,b)$-leaper graph on $\mathbb{Z}^2$ (moves $(\pm a,\pm b)$, $(\pm b,\pm a)$) has odd independence density exactly $7/16$; the upper bound holds for every independent set in which no outside vertex has all eight neighbours in the set, and on the $n\times n$ board every odd independent set has at most $\frac{7}{16}(n+2\max(a,b)+2)^2$ vertices for $n>6\max(a,b)-2$. (2) On a product of $d\ge 2$ cycles of lengths at least $4$ with $N$ vertices, independent sets with no full outside neighbourhood have at most $\frac{2d-1}{4d}N$ vertices (Fernández Burló for equal side lengths, Gonzalez for $d=2$; for unequal sides with $d\ge 3$ it follows from our proof), and those attaining this bound are exactly the sets $U\setminus C$, where $U$ is a colour class of the bipartite torus and $C\subseteq U$ contains exactly one neighbour of every vertex of the other class; an unsaturated set attains the bound if and only if its complement induces a disjoint union of stars $K_{1,2d}$. Whether such a $C$ exists on a given even torus is a bipartite perfect-code question; it does when $4d$ divides every side length. (3) For the bishop graph $B$ on a board with $2\le p\le q$ rows and columns and every integer $t\ge 2$, with $w=(t-1)(p-1)+2$, we have $\alpha(B^t)=2\lceil q/w\rceil$ and $\chi(B^t)=\lceil p\min(q,w)/2\rceil$. All three are proved on paper. This is a preprint and has not been peer reviewed.

**Background.** For the knight, $(a,b)=(1,2)$, the density $7/16$ and the finite-board asymptotics $\frac{7}{16}n^2+O(n)$ are due to Gonzalez (Zenodo, doi:10.5281/zenodo.21994869, Theorem 22), improving the bounds of Caro et al. (Proposition 24). Gonzalez also proved the case $t=2$ of result (3) (his Theorem 18), which gives the odd independence number and strong odd chromatic number of rectangular bishop graphs (Problem 31 of Caro et al.). Fernández Burló (Zenodo, doi:10.5281/zenodo.24690142) proved that the odd independence density of $\mathbb{Z}^d$ is $\frac{2d-1}{4d}$ and that the torus bound in (2) holds for equal side lengths (his Theorem 1.1 and Corollary 1.4); his Remark 5(1) asks for a description of the extremal sets, and result (2) answers the finite-torus version of that question. We found no earlier statement of (1) for leapers other than the knight, of the equality description in (2), or of (3) for $t\ge 3$ (arXiv, Zenodo, web, and the works citing Caro et al.: Semantic Scholar lists one, part I of their series, arXiv:2509.20763; the OpenAlex list could not be retrieved; searched 5 December 2026); this is not a claim of priority.

**Method.** For (1) and (2) we count edges of the subgraph induced by the unselected vertices on a torus: every component has at least $9$ vertices for a leaper (using that all moves have the same length and that $\mathbb{Z}^2$ has no equilateral triangles) and at least $2d+1$ vertices for the grid, and translated boxes are embedded in tori with unselected padding. This follows the pattern of Gonzalez's proof for the knight. The leaper construction removes a periodic set $C$ of density $1/16$ from one checkerboard class; leapers with two odd step lengths reduce to the opposite-parity case by the map $(x,y)\mapsto((x+y)/2,(x-y)/2)$. For (3) we compute the exact reach of $t$ bishop moves as a total-variation bound on the visited rows and use blocks of $w$ consecutive columns with copied (for even $t$, reflected) colourings, as in Gonzalez's reflected orbits for $t=2$.

**Verification.** The archive contains Python 3 scripts (standard library, exact integer arithmetic, assertions behind every success line, no saved results). They check the finite ingredients of the leaper proof and the periodic witnesses for all $66$ leapers with $1\le a<b\le 12$; enumerate all unsaturated sets on six small 2D tori and compare the equality sets with the family in (2); check the reach formula for every pair of squares on $164$ boards ($2\le p\le 9$, $p\le q\le 25$) and powers $2\le t\le 8$ together with the colourings and independent sets; and compute $\alpha(B^t)$ and $\chi(B^t)$ exhaustively on $96$ small cases with a separately written program. A mutation test confirms that each check rejects a corrupted input. Run `cd verify && sh run_all.sh`; it takes about $10$ s of user CPU time and $17$–$22$ s of wall time on an Apple M5 Max (Python 3.9.6, one thread). The scripts do not check the proofs.

**Scope and limits.** For the knight, result (1) reproves Gonzalez's theorem. For other leapers we give only an upper bound on finite boards, with no matching lower bound. Result (2) concerns finite tori with all sides at least $4$, not all extremal sets in $\mathbb{Z}^d$. For $t\ge 3$ result (3) concerns $\alpha$ and $\chi$ of the power graph $B^t$, not odd independence of $B$. The proofs were checked with AI assistance and by an independent AI referee, not by specialists.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [odd-independence-leapers-bishop-powers.pdf](odd-independence-leapers-bishop-powers.pdf) | 118,992 | `36acbff9d462f5aa7aa6c593ca12d7d4` |
| [odd-independence-leapers-bishop-powers.zip](odd-independence-leapers-bishop-powers.zip) | 140,576 | `af374897c50d486bbbde39578b67e497` |

## How to cite

```bibtex
@misc{pullagurla_odd_independence_leapers_bishop_powers,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Odd independence in leaper graphs and grid tori, and powers of rectangular bishop graphs},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24864369},
  url          = {https://doi.org/10.5281/zenodo.24864369}
}
```
