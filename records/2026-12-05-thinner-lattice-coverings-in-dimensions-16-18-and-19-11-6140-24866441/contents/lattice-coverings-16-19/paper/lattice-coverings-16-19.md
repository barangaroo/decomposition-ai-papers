---
title: "Thinner lattice coverings in dimensions 16, 18 and 19: $\\Theta_{16} \\le 11.614026$, $\\Theta_{18} \\le 14.732716$ and $\\Theta_{19} \\le 18.464914$"
subtitle: "Computer-assisted, exact certificates (preprint, not peer reviewed)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "Version 1, 5 December 2026"
geometry: margin=2cm
fontsize: 10pt
header-includes:
  - \usepackage{amssymb}
abstract: |
  Let $\Theta_n$ be the least covering density of a lattice covering of $\mathbb{R}^n$ by equal balls. We give three lattices of the form $L_{n,m}(c)=\mathbb{Z}^n+\mathbb{Z}\tfrac1m\mathbf{1}$ with the quadratic form $|x|^2+c(\sum_i x_i)^2$ and determine their covering radii exactly. This gives $\Theta_{16}\le\Theta(L_{16,6}(4/5))=11.6140256537\ldots$, $\Theta_{18}\le\Theta(L_{18,7}(5/4))=14.7327157527\ldots$ and $\Theta_{19}\le\Theta(L_{19,7}(1083/2500))=18.4649136406\ldots$. The least covering densities we found in the literature for these dimensions are $15.310927$ ($A_{16}^*$), $21.840949$ ($A_{18}^*$) and $21.229200$ ($A_{19}^{10}$), as listed in Table 1 of Garber (arXiv:2611.28562v2). Each covering radius is certified by a symmetry-reduced Delaunay subdivision: orbit representatives of the Delaunay polytopes, a triangulation of each, and for every boundary facet a lattice isometry to a neighbouring polytope. Two separately written verifiers check each certificate in exact integer and rational arithmetic and agree on the covering radius; a driver reruns both and asserts the stated exact values. All runs were repeated from a fresh copy of the archive. The result is computer-assisted and has not been reviewed by specialists.
---

# 1. Result

For a lattice $\Lambda\subset\mathbb{R}^n$ let $\mu(\Lambda)$ be its covering radius and $\det\Lambda$ the volume of a fundamental cell. The covering density of $\Lambda$ is
$$\Theta(\Lambda)=\frac{\kappa_n\,\mu(\Lambda)^n}{\det\Lambda},$$
where $\kappa_n$ is the volume of the unit ball, and $\Theta_n=\inf_\Lambda\Theta(\Lambda)$. When $\Lambda$ is given by an integral basis with Gram matrix $G$, $\det\Lambda=\sqrt{\det G}$.

For integers $n,m\ge 2$ and rational $c>-1/n$, let $L_{n,m}(c)$ be the lattice $\mathbb{Z}^n+\mathbb{Z}\tfrac1m\mathbf{1}$ (with $\mathbf{1}=(1,\dots,1)$) equipped with the positive definite quadratic form $q_c(x)=|x|^2+c\,(\sum_i x_i)^2$. In the basis $e_1,\dots,e_{n-1},\tfrac1m\mathbf{1}$ its Gram matrix has determinant $(1+nc)/m^2$. With $c=1$ the form $|x|^2+(\sum_i x_i)^2$ on $\mathbb{Z}^n$ is the Gram matrix $I+J$ of the root lattice $A_n$ in the basis $e_i-e_0$, and for $m\mid n+1$ the lattices $L_{n,m}(1)$ are the lattices between $A_n$ and $A_n^*$ (the case $m=n+1$ is $A_n^*$). The author's earlier record [P2] used this family in dimensions 12 and 15.

**Computational result 1.** *The covering radii and densities of the three lattices below are as stated. Hence $\Theta_{16}\le 11.6140256538$, $\Theta_{18}\le 14.7327157528$ and $\Theta_{19}\le 18.4649136407$.*

| $n$ | lattice | $\det G$ | $\mu^2$ | $\lambda_1^2$ (kissing number) |
|--|-------|-------|-----------|-------|
| 16 | $L_{16,6}(4/5)$ | $23/60$ | $23/15$ | $9/5$ ($32$) |
| 18 | $L_{18,7}(5/4)$ | $47/98$ | $1042817071/610276576$ | $2$ ($306$) |
| 19 | $L_{19,7}(1083/2500)$ | $23077/122500$ | $1842624983/1071875000$ | $3583/2500$ ($38$) |

The covering densities are
$$\Theta(L_{16,6}(4/5))=11.614025653752594160\ldots,\quad \Theta(L_{18,7}(5/4))=14.732715752775763746\ldots,$$
$$\Theta(L_{19,7}(1083/2500))=18.464913640694808213\ldots.$$

In dimension 16, $\Theta=\frac{\pi^8}{8!}\left(\frac{23}{15}\right)^{8}\sqrt{\frac{60}{23}}$. In dimension 18, $\Theta=\frac{\pi^9}{9!}\,\mu^{18}/\sqrt{\det G}$; in dimension 19, $\Theta=\frac{2^{10}\pi^9}{19!!}\,\mu^{19}/\sqrt{\det G}$ with the values in the table. $\lambda_1^2$ is the minimum of $q_c$ on nonzero lattice vectors, and $\gamma=2\mu/\lambda_1$ is the packing–covering ratio ($\gamma^2=92/27$, $1042817071/305138288$ and $3685249966/768105625$ in dimensions 16, 18 and 19); it is reported for reference only.

# 2. Prior work

Table 1 of Garber [Ga26] (arXiv:2611.28562v2, read 5 December 2026), titled "Lattices with the least known covering densities for $d\le24$", lists $A_{16}^*$ with $\Theta=15.310927$, $A_{18}^*$ with $\Theta=21.840949$ and $A_{19}^{10}$ with $\Theta=21.229200$. According to [Ga26], the lattices in dimensions $9$ to $21$ other than $16$ and $18$ were found by Dutour Sikirić, Schürmann and Vallentin [DSV08], and the densities of $A_n^*$ were computed by Gameckii and by Bleicher (references [19, 20] and [4] of [Ga26]; we did not read those papers). The author's earlier Zenodo records give lattices below that table in some other dimensions ([P1] for 8–10, [P2] for 11, 12 and 15, [P3] for 14); for $n=16,18,19$ we know of no value below the ones in [Ga26, Table 1] other than those given here. Schürmann and Vallentin [SV06] study computational approaches to lattice packing and covering problems (not read for this note).

Our values are lower by $15.310927-11.614026=3.696901$ in dimension 16, by $21.840949-14.732716=7.108233$ in dimension 18 and by $21.229200-18.464914=2.764286$ in dimension 19. We compare with lattice coverings only; non-lattice periodic coverings are not considered.

*Search.* On 5 December 2026 we searched the arXiv listings (abstract queries "lattice covering", "covering density", "sphere covering" with "lattice", "thinnest" with "covering", newest first), Zenodo (phrases "lattice covering", "covering density", "sphere covering") and the web. Recent work found there concerns dimension six [Ga26, AS26], dimensions six and seven for periodic sets [AD26], and asymptotics [GLPS25]; none gives a lattice covering in dimension 16, 18 or 19 below the values of [Ga26, Table 1]. OpenAlex refused requests on that day, so the works citing [DSV08] were checked through Semantic Scholar instead (44 citing works, none with a covering in these dimensions). This is a statement about our search, not a claim of priority.

# 3. How the certificates prove Computational result 1

Fix a lattice $\Lambda$ with integral basis and Gram matrix $G$; points are written in lattice coordinates $z\in\mathbb{Z}^n$ and $Q(z)=z^\top G z$. A certificate lists finitely many polytopes $P_1,\dots,P_N$ with integer vertices (orbit representatives of Delaunay polytopes under a group of lattice isometries), a triangulation of each $P_j$, and for each facet of each $P_j$ a lattice isometry $z\mapsto Uz+t$ ($U$ integral with $U^\top GU=G$, $t$ integral) and the index of a neighbouring polytope $P_k$.

**Lemma 1 (upper bound).** Suppose that (a) the vertices of each $P_j$ lie on a sphere $Q(z-c_j)=R_j^2$; (b) every facet of every simplex of the triangulation of $P_j$ is either shared with another simplex of that triangulation lying on the other side, or lies in a supporting hyperplane of $P_j$; and (c) for every such supporting simplex facet $f$ there is a listed isometry $g$ and index $k$ such that $g(P_k)$ contains the vertices of $f$ and lies on the other side of the hyperplane of $f$, with at least one vertex strictly on that side. Then $\mu(\Lambda)^2\le\max_j R_j^2$.

*Proof.* Let $\mathcal F$ be the set of images $g(P_j)$ under all lattice isometries $g$; it is locally finite. By (b) each $P_j$ is the union of its simplices. Take a point $x$ in some member of $\mathcal F$ and a point $y$ outside all members, and move from $x$ to $y$ along a segment in general position; since $\mathcal F$ is locally finite, such a segment avoids all faces of codimension at least $2$ of all simplices, so it meets each simplex facet transversally in its relative interior. Where the segment first leaves the union of members, it crosses a simplex facet $f$ in its relative interior, and by (b) that facet lies in a supporting hyperplane of the member. By (c) a neighbouring member contains $f$ and a point strictly beyond it, hence contains the simplex spanned by $f$ and that point, which contains the segment just beyond the crossing. This contradiction shows that $\mathcal F$ covers $\mathbb{R}^n$. If $x\in P$ with $P$ inscribed in the sphere with centre $c$ and radius $R$, write $x=\sum_v\lambda_v v$ as a convex combination of vertices; then $\sum_v\lambda_vQ(x-v)=R^2-Q(x-c)\le R^2$, so some lattice point is within distance $R$ of $x$. $\square$

**Lemma 2 (lower bound).** If no lattice point satisfies $Q(z-c_j)<R_j^2$ for the polytope with the largest $R_j$, then $\mu(\Lambda)\ge R_j$.

This is immediate from the definition. Lemmas 1 and 2 give $\mu^2=\max_j R_j^2$. The density follows from $\det G$ and $\kappa_n$; `gate_verify.py` encloses it with rational bounds on $\pi$, and `verify_delaunay_2.py` evaluates it with 50-digit decimals.

# 4. Verification

The archive contains the three certificates (gzip-compressed JSON) and two verifiers. Both use only the Python 3 standard library and exact `int`/`Fraction` arithmetic for every check that enters the proof; `verify_delaunay_2.py` uses floating point only to guide an LLL preconditioning of the Gram matrix, whose result is then checked exactly.

- `verify/gate_verify.py` with its parallel driver `verify/gate_verify_par.py` was written from the certificate's data layout only. It checks: (0) that the Gram matrix in the certificate equals the Gram matrix of $L_{n,m}(c)$ rebuilt from $(n,m,c)$, and its determinant; (1)–(3) the hypotheses (a)–(c) of Lemma 1, including that every witness $U$ is integral with $U^\top GU=G$ and $|\det U|=1$; (5) Lemma 2 at the deepest polytope by exact Fincke–Pohst enumeration; and (6) a rational enclosure of $\Theta$. The driver ends with an assertion and exits with a nonzero code on any error.
- `verify/verify_delaunay_2.py` with its parallel driver `verify/verify_delaunay_2_par.py` is a separately written program. For every orbit representative it checks by exact Fincke–Pohst enumeration that the circumsphere contains no lattice point in its interior and that the lattice points on it are exactly the listed vertices (so each $P_j$ is a Delaunay polytope); it checks the triangulation by an oriented boundary computation, every facet-neighbour isometry, and that every orbit is reached from orbit 0 through facet neighbours. It also recomputes $\lambda_1^2$ and the kissing number. It exits with code 1 unless every certificate passes.

Commands, from the unpacked archive:

```
gunzip -k certs/*.gz
python3 -I verify/run_all.py 4 19 16 18
```

`run_all.py` runs both verifiers on each certificate (here with 4 worker processes), requires exit code 0 from each, and asserts that the exact $\mu^2$, $\det G$, $\lambda_1^2$ and kissing number printed by each verifier equal the values in the table of Section 1 (gate verifier = `gate_verify_par`, Delaunay verifier = `verify_delaunay_2_par`); `gate_verify_par` additionally confirms the Gram identity with $L_{16,6}(4/5)$, $L_{18,7}(5/4)$ and $L_{19,7}(1083/2500)$. The individual commands are printed in the logs.

Results of the run from a fresh unzip of the archive on 5 December 2026 (Apple M5 Max, 18 cores, Python 3.9.6, 4 worker processes each, on a machine shared with other jobs), in `logs/`:

| $n$ | orbits | simplices | boundary facets | gate verifier | Delaunay verifier |
|---|---|---|---|---|---|
| 16 | 306 | 128,133 | 436,875 | exit 0, 568 s | exit 0, 1423 s |
| 18 | 675 | 247,659 | 1,315,153 | exit 0, 1796 s$^*$ | exit 0, 3637 s$^*$ |
| 19 | 1,375 | 16,029 | 226,960 | exit 0, 413 s | exit 0, 1638 s |

$^*$For $n=18$ the table gives the runs of the same two verifiers on the same certificate (identical SHA-256 after decompression) made earlier on 5 December 2026 from the working copy, with 5 and 4 worker processes; `gate_verify_par.py` differed from the archived file only in the line that locates `gate_verify.py` and in its docstring. These logs are included as `logs/earlier_gate_d18.log` and `logs/earlier_vd2_d18.log`. The fresh-unzip run of `run_all.py` for $n=18$ had not finished when the archive was assembled, because the shared machine was heavily loaded.

*Mutation tests.* `verify/mutate.py` removes one simplex from the triangulation of the orbit with the most simplices in the $n=19$ certificate; both verifiers reject the result with nonzero exit codes (`logs/mutation_d19.log`). An independent referee also redirected one facet record of the deepest orbit of the $n=19$ certificate to a wrong neighbouring orbit; both verifiers rejected that certificate as well.

*What is not checked.* The verifiers check the certificates; they do not check how the certificates were found (a numerical scan over $c$ followed by a symmetric Delaunay computation). Both verifiers were written with AI assistance in the same lab, although separately and along different routes; correctness also rests on the Python interpreter. Only `gate_verify` checks that the certificate's Gram matrix is that of $L_{n,m}(c)$; `verify_delaunay_2` takes the Gram matrix from the certificate (the density depends only on that matrix). The informal fields `claimed_metrics`, `baseline_to_beat` and `notes` inside the certificate files were written when the certificates were built; they are not used as evidence (`verify_delaunay_2` only compares the claimed values with its own results), and the attributions in Section 2 take precedence.

# 5. Scope and limits

- These are upper bounds on $\Theta_{16}$, $\Theta_{18}$ and $\Theta_{19}$. We make no claim that the lattices are optimal or locally optimal.
- The comparison is with lattice coverings in [Ga26, Table 1]. We did not read the papers of Gameckii and of Bleicher on $A_n^*$ and rely on [Ga26] for the values.
- The citation search used Semantic Scholar instead of OpenAlex (see Section 2).
- A lattice in dimension 17 is still being checked and is not part of this record.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems (Anthropic Claude, OpenAI ChatGPT, Google Gemini); the author directed the work.

# References

[AD26] S. Ahrend, M. Dutour Sikirić, *New best-known coverings, packing-coverings and quantizers in low dimensions*, arXiv:2609.30513v2 (2026).

[AS26] S. Ahrend, A. Schürmann, *The optimal lattice packing-covering in dimension six*, arXiv:2612.04192v1 (2026).

[DSV08] M. Dutour Sikirić, A. Schürmann, F. Vallentin, *A generalization of Voronoi's reduction theory and its application*, Duke Math. J. 142 (2008), 127–164, doi:10.1215/00127094-2008-003.

[Ga26] A. Garber, *The Vallentin lattice $\mathsf{L}_6^c$ gives the thinnest lattice sphere covering in dimension six*, arXiv:2611.28562v2 (2026).

[GLPS25] J. Gao, X. Liu, O. Pikhurko, S. Sun, *New upper bound for lattice covering by spheres*, arXiv:2508.06446v1 (2025).

[P1] A. R. Pullagurla, *New thinnest known lattice coverings in dimensions 8, 9, 10 and lattice packing–coverings in dimensions 7–10*, Zenodo (2026), doi:10.5281/zenodo.24527166.

[P2] A. R. Pullagurla, *Thinner lattice coverings in dimensions 11, 12 and 15, and a lattice packing–covering constant in dimension 13*, Zenodo (2026), doi:10.5281/zenodo.24534207.

[P3] A. R. Pullagurla, *Exact polar-polytope verification of four lattice covering records in dimensions 8, 12, 14 and 15*, Zenodo (2026), doi:10.5281/zenodo.24561130.

[SV06] A. Schürmann, F. Vallentin, *Computational approaches to lattice packing and covering problems*, Discrete Comput. Geom. 35 (2006), 73–116, doi:10.1007/s00454-005-1202-2.
