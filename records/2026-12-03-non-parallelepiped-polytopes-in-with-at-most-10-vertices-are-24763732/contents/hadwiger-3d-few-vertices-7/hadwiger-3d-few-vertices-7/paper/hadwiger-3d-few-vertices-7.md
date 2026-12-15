---
title: "Non-parallelepiped polytopes in $\\mathbb{R}^3$ with at most $10$ vertices are illuminated by $7$ directions (Lean 4 verified)"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "3 December 2026 (v1)"
geometry: margin=2.5cm
fontsize: 11pt
monofont: Menlo
monofontoptions: "Scale=0.85"
header-includes:
  - \usepackage{amsmath,amssymb}
---

## Abstract

Let $K = \operatorname{conv}(V) \subset \mathbb{R}^3$ be a convex polytope with nonempty interior and $|V| \le 10$ that is not a parallelepiped. We prove that $K$ is illuminated by $7$ directions; equivalently, $K$ is covered by $7$ smaller positive homothetic copies $rK + v_i$ with a single ratio $r \in (0,1)$, so its Hadwiger covering number satisfies $c(K) \le 7$. Because $c(P) \le |V(P)|$ for every polytope $P$ (a folklore bound), the statement has content only for $|V| \in \{8, 9, 10\}$. By Euler's formula it covers every non-parallelepiped $3$-polytope with at most $7$ facets. The bound $7$ is attained in this class: a cube with one corner cut off has $c = 7$ (prose proof, not formalised).

Method: we use the short shadow boundary theorem of Aiger, Har-Peled and Žužić (arXiv:2611.32334): after an affine normalisation there is a direction $w$ whose shadow boundary has length $< 12$ in the norm of $S = \frac{1}{2}(K-K)$. When the shadow boundary has at most $10$ vertices, a combinatorial "reach" argument splits it into $5$ pieces, each lit by one direction; $\pm w$ light the rest of $\partial K$. The argument stops at $10$: for $11$ vertices the abstract reach map $i \mapsto i+2$ escapes it.

Verification: the two main statements (illumination and covering form) are proved in Lean 4 (v4.33.1, Mathlib v4.33.1) with no `sorry`; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. They are stated in a separate challenge file using Mathlib definitions only, and a check confirms the proved theorems have the identical kernel types. The Lean proof builds on the formalization shipped with arXiv:2611.32334, which we redistribute unchanged.

## 1. Statement

For a convex body $K \subset \mathbb{R}^3$ (compact, convex, nonempty interior), a nonzero direction $u$ *illuminates* $x \in \partial K$ if $x + tu \in \operatorname{int} K$ for some $t > 0$. The illumination number $I(K)$ is the least number of directions illuminating all of $\partial K$, and $c(K)$ is the least number of smaller positive homothets $rK + v$, $0<r<1$, covering $K$. Boltyanski showed $I(K) = c(K)$ [Bol60]; the Lean files prove both forms separately.

**Theorem 1.** *Let $V \subset \mathbb{R}^3$ be a finite set with $|V| \le 10$ such that $K = \operatorname{conv}(V)$ has nonempty interior and $K$ is not an affine image of $[-1,1]^3$. Then $\partial K$ is illuminated by $7$ nonzero directions, and there are $r \in (0,1)$ and $v_1, \dots, v_7 \in \mathbb{R}^3$ with $K \subseteq \bigcup_{i=1}^{7} (rK + v_i)$.*

In Lean (file `lean/Hadwiger7Challenge.lean`), the hypotheses are `V.card ≤ 10`, `(interior (convexHull ℝ ↑V)).Nonempty`, and the negation of `∃ A b, convexHull ℝ ↑V = (fun x => A x + b) '' {x | ∀ i, |x i| ≤ 1}` with `A` a continuous linear equivalence of `EuclideanSpace ℝ (Fin 3)`. The conclusions are the two displayed properties (theorems `hadwiger_3d_polytope_le_10_vertices_illumination` and `hadwiger_3d_polytope_le_10_vertices_c7`). Since $V$ is any generating set, Theorem 1 applies to every polytope with at most $10$ vertices.

**What is trivial and what is not.** For every convex polytope $P$, $I(P) \le |V(P)|$. This is folklore: pick $o \in \operatorname{int} P$ and, for each vertex $v$, the direction $o - v$. A boundary point $x$ is a convex combination of vertices of a face containing it with some vertex $v$ having weight $\lambda > 0$; then for $0 < t \le \lambda$ the point $x + t(o - v)$ is a convex combination with positive weight $t$ on $o$, hence interior. So Theorem 1 is immediate when $|V| \le 7$, and its content is the cases $|V| = 8, 9, 10$.

**Corollary 2 (prose deduction from Theorem 1).** *Every non-parallelepiped convex $3$-polytope with at most $7$ facets has $c(K) \le 7$.* Indeed every vertex has degree $\ge 3$, so $2E \ge 3V$, and Euler's formula $V - E + F = 2$ gives $V \le 2F - 4 \le 10$. This deduction is not formalised separately.

**Proposition 3 (sharpness in the class; prose proof, not formalised).** *Let $C = [-1,1]^3$ and let $K = C \cap H$, where $H$ is a closed half-space containing $7$ of the $8$ vertices of $C$ but not the eighth (for example $H = \{x + y + z \le 2.4\}$). Then $K$ has $10$ vertices and $7$ facets, and $c(K) = I(K) = 7$.*

*Proof.* The boundary plane of $H$ separates one cube vertex from the other $7$, so it meets exactly the $3$ cube edges at that vertex; hence $K$ has $7 + 3 = 10$ vertices and $6 + 1 = 7$ facets, and is not a parallelepiped. Let $p = (\varepsilon_1, \varepsilon_2, \varepsilon_3)$, $\varepsilon_i = \pm 1$, be one of the $7$ cube vertices in $K$. If $u$ illuminates $p$, then $p + tu \in \operatorname{int} K \subseteq \operatorname{int} C$ for some $t > 0$, so $\varepsilon_i (p_i + t u_i) < 1 = \varepsilon_i p_i$, i.e. $\varepsilon_i u_i < 0$ for $i = 1,2,3$. Thus $u$ lies in the open orthant $\{u : \varepsilon_i u_i < 0 \text{ for all } i\}$. The $7$ vertices determine $7$ pairwise disjoint open orthants, so one direction illuminates at most one of them and $I(K) \ge 7$. Theorem 1 gives $c(K) \le 7$, and $c(K) = I(K)$ [Bol60]. $\square$

## 2. Prior work

Hadwiger's covering problem asks whether $c(K) \le 2^n$ for every convex body $K \subset \mathbb{R}^n$, with equality only for parallelepipeds; Levi [Lev55] proved the case $n = 2$. In $\mathbb{R}^3$ the general bound was $16$ (Papadoperakis [Pap99]), then $14$ (Prymak, arXiv:2112.10698 [Pry23]). Aiger, Har-Peled and Žužić (arXiv:2611.32334 [AHZ26]) proved $c(K) \le 8$ for every convex body in $\mathbb{R}^3$, with a Lean 4 formalization in the arXiv ancillary files. Their paper has not, to our knowledge, been refereed; in its concluding remarks (Section 4 of v3) it leaves open whether every convex body in $\mathbb{R}^3$ other than an affine cube satisfies $c(K) \le 7$. Theorem 1 answers that question for polytopes with at most $10$ vertices only.

For centrally symmetric bodies, Lassak [Las84] proved $c(K) \le 8$ in $\mathbb{R}^3$. Sun and Vritsiou (arXiv:2407.10314 [SV24]) proved the illumination conjecture for $1$-symmetric bodies in all dimensions, using pairs of opposite directions. The lab's earlier record (doi:10.5281/zenodo.24734558 [Pul26b]) gives $c(K) \le 6$ for all centrally symmetric non-parallelepipeds in $\mathbb{R}^3$, using the same AHZ formalization; a related lab record treats centrally symmetric $3$-polytopes with at most $12$ vertices (doi:10.5281/zenodo.24587487 [Pul26a]). Theorem 1 does not assume symmetry.

Martini [Mar87] proved $I(P) \le 3 \cdot 2^{n-2}$ for belt polytopes $P \subset \mathbb{R}^n$ other than parallelotopes (so $\le 6$ in $\mathbb{R}^3$), and Boltyanski extended this to belt bodies; we take both statements from the survey of Bezdek and Khan (arXiv:1602.06040 [BK16], Theorem 2.15), as we could not read Martini's paper. Livshyts and Tikhomirov (arXiv:1710.05070 [LT19]) proved that a convex body sufficiently close to the cube in the Banach–Mazur distance, and not a parallelotope, satisfies $c(K) \le 2^n - 1$; in $\mathbb{R}^3$ this gives $c(K) \le 7$ near the cube, without an explicit neighbourhood.

Search: we found no earlier statement of $c(K) \le 7$ for non-parallelepiped $3$-polytopes with $8$, $9$ or $10$ vertices (OpenAlex and arXiv title/abstract searches on "illumination", "Hadwiger covering", "polytopes few vertices", and the survey [BK16], 3 December 2026). A 2026 University of Calgary thesis on polytope illumination (Ivanov, doi:10.11575/prism/51075) appeared in the search; we could not read it. This is not a claim of priority.

## 3. Tools from [AHZ26]

Translate $K$ so that $0 \in \operatorname{int} K$. Let $S = \frac{1}{2}(K - K)$ and $\|\cdot\|_S$ its norm. For a unit vector $w$, let $\pi_w$ be the orthogonal projection onto $w^\perp$ and let $\Sigma(K,w)$ be the *shadow boundary*: the points of $\partial K$ illuminated neither by $w$ nor by $-w$. The direction $w$ is *segment-free* if no segment in $\partial K$ is parallel to $w$. For such $w$, $\Sigma(K,w)$ is a closed curve $\gamma(\theta)$, $\theta \in [0, 2\pi]$, lying over the boundary of the planar convex set $M = \pi_w(K)$, and $\pm w$ illuminate $\partial K \smallsetminus \Sigma(K,w)$. Write $L_S$ for the $\|\cdot\|_S$-length (variation) of a curve. All of the following are proved in [AHZ26] and formalized in its Lean files.

**Lemma 4 (short arcs).** *If an arc $\gamma([a,b]) \subseteq \partial K$ has $L_S(\gamma|_{[a,b]}) < 2$, it is illuminated by one direction.*

**Lemma 5 (short shadow boundary).** *If $K$ is not a parallelepiped then, after an affine change of coordinates, there is a segment-free $w$ with $L_S(\Sigma(K,w)) < 12$.*

From Lemma 5, $6$ arcs of length $< 2$ plus $\pm w$ give $c(K) \le 8$. Theorem 1 replaces $6$ arcs by $5$ when $M$ has at most $10$ vertices.

## 4. Proof of Theorem 1

**Reach function.** For $a \in \mathbb{R}$ let $R(a) = \sup\{ b \ge a : \gamma([a,b]) \text{ is illuminated by one direction}\}$. Since the whole curve is not illuminated by one direction, $a < R(a) < a + 2\pi$; $R$ is monotone and $R(a + 2\pi) = R(a) + 2\pi$, and $\gamma([a, R(a)])$ is not illuminated by one direction, so Lemma 4 gives $L_S(\gamma|_{[a,R(a)]}) \ge 2$. Two consequences (Lean: `five_cut_of_iter5_gt`, `curveVar_ge_twelve_of_iter6_le`):

- if $R^5(a_0) > a_0 + 2\pi$ for some $a_0$, then $\Sigma(K,w)$ is covered by $5$ arcs each illuminated by one direction;
- if $R^6(a_0) \le a_0 + 2\pi$ for some $a_0$, then $6$ consecutive non-illuminable arcs fit in one period and $L_S(\Sigma(K,w)) \ge 12$.

**Lemma 6 (discrete dichotomy, Lean: `discrete_reach_dichotomy_le_10`).** *Let $1 \le n \le 10$ and let $\rho : \mathbb{Z} \to \mathbb{Z}$ be monotone with $\rho(i+n) = \rho(i) + n$ and $i + 1 \le \rho(i) \le i + n - 1$. Then $\rho^5(i) \ge i + n$ or $\rho^6(i) \le i + n$ for some $i$.*

*Proof.* Otherwise $\rho^5(i) \le i + n - 1$ and $\rho^6(i) \ge i + n + 1$ for all $i$. By monotonicity, $\rho(i + n - 1) \ge \rho(\rho^5(i)) \ge i + n + 1$, so $\rho(j) \ge j + 2$ for all $j$. Then $j + 10 \le \rho^5(j) \le j + n - 1$, so $n \ge 11$. $\square$

For $n = 11$ the map $\rho(i) = i + 2$ has $\rho^5(i) = i + 10 < i + 11 < i + 12 = \rho^6(i)$, so Lemma 6 fails at $n = 11$.

**Lemma 7 (polygonal shadow, Lean: `ten_shadow_vertex_sharp_5cut`).** *Let $w$ be segment-free, let $M = \pi_w(K)$ be the convex hull of at most $10$ points, and let $L_S(\Sigma(K,w)) < 12$. Then $\Sigma(K,w)$ is illuminated by $5$ directions.*

*Proof sketch.* Let $\theta_0 < \dots < \theta_{n-1}$ be the angles of the $n \le 10$ vertices of $M$, extended periodically. Because $w$ is segment-free, the upper and lower boundary heights of $K$ agree over $\partial M$; concavity of the upper height and convexity of the lower height then force $\gamma$ to be affine over each edge of $M$. So for $\theta \in (\theta_i, \theta_{i+1})$, every supporting functional of $K$ at $\gamma(\theta)$ also supports $K$ at $\gamma(\theta_i)$ and $\gamma(\theta_{i+1})$. Hence a direction illuminating the vertex points $\gamma(\theta_i), \dots, \gamma(\theta_j)$ illuminates the whole arc between them and the open edges on either side. Define $\rho(i)$ as the least $j > i$ such that $\{\gamma(\theta_i), \dots, \gamma(\theta_j)\}$ is not illuminated by one direction. Then $\rho$ satisfies the hypotheses of Lemma 6 and $R(\theta_i) \le \theta_{\rho(i)}$. If $\rho^6(i_0) \le i_0 + n$, then $R^6(\theta_{i_0}) \le \theta_{i_0} + 2\pi$ and $L_S \ge 12$, a contradiction. So $\rho^5(i_0) \ge i_0 + n$ for some $i_0$, and the five blocks $[\rho^m(i_0), \rho^{m+1}(i_0))$, $m = 0, \dots, 4$, give $5$ directions covering one full period. $\square$

**Proof of Theorem 1.** Apply an affine map so that Lemma 5 gives a segment-free $w$ with $L_S(\Sigma(K,w)) < 12$; affine maps preserve $|V|$, the parallelepiped property, illumination and covering. The projection $\pi_w(K) = \operatorname{conv}(\pi_w(V))$ is the hull of at most $10$ points, so Lemma 7 gives $5$ directions for $\Sigma(K,w)$; with $\pm w$ we get $7$ directions for $\partial K$. Pull back, and pass from illumination to covering with one ratio $r \in (0,1)$ (formalized in [AHZ26]). In Lean: `polytope_le_10_vertices_illumination` and `polytope_le_10_vertices_c7`. $\square$

## 5. Planar shadow boundaries (lemma)

**Lemma 8 (Lean, in the challenge file: `hadwiger_3d_planar_shadow_illumination`, `hadwiger_3d_planar_shadow_c6`).** *Let $K \subset \mathbb{R}^3$ be a convex body and $w$ a segment-free unit vector such that $\Sigma(K,w)$ lies in an affine plane. Then $\partial K$ is illuminated by $6$ directions and $c(K) \le 6$.*

This is Levi's four-direction theorem for the planar body $\pi_w(K)$ [Lev55], lifted to the plane of $\Sigma(K,w)$, plus $\pm w$. The one point needing care is that, without symmetry, the plane may support $K$ (for example, the base of a pyramid with $w$ perpendicular to the base). Then the lifted directions only weakly illuminate some points, and each is tilted slightly into $K$ by a compactness argument. In the Lean statement, "shadow boundary in a plane" is the hypothesis that every boundary point illuminated by neither $w$ nor $-w$ satisfies $\langle n, x\rangle = c$ for a fixed $n \ne 0$.

## 6. Further statements proved in Lean outside the challenge interface

The following are proved in Lean with the same three axioms, but they are stated with the project's own definitions (for example `halvedDiff`, `σSphere`, `reachAsym`, `ArcIllum`, `activeFace`) rather than in the Mathlib-only challenge file. **Their Lean statements have not been independently audited against the prose below.**

- **Low mean width** (`hadwiger_3d_low_mean_width_illumination`, `..._c7`). If $0 \in \operatorname{int} K$, the unit ball lies in $S$, and $\int_{S^2} h_S \, d\tilde\sigma < 5/4$, then $c(K) \le 7$. This follows from the averaging argument of [AHZ26] with the threshold $10$ instead of $12$: some segment-free $w$ has $L_S(\Sigma(K,w)) < 8 \cdot \frac{5}{4} = 10$, so $5$ arcs of length $< 2$ suffice. It is not limited to polytopes. As an example, the regular tetrahedron has $\int h_S \, d\tilde\sigma \approx 1.2901 > 5/4$ in the normalisation used by the script (floating-point value from `verify/verify_asymmetric_7.py`), so this criterion does not cover it.
- **Three-point lemma** (`asymmetric_three_point_circle_map`). If $R^5(t) \le t + 2\pi < R^6(t)$ for all $t$, then for any $a < b < c < a + 2\pi$ one of the open arcs $(a,b)$, $(b,c)$, $(c, a+2\pi)$ contains a closed sub-arc not illuminated by one direction.
- **A rigidity lemma** (`asymmetric_converging_side_rigidity`). This is a statement about supporting functionals at boundary points of $K$ lying beyond the chord between two prescribed points of $K$; see the Lean docstring for the exact hypotheses.
- **General polygonal-shadow form** (`ten_shadow_vertex_sharp_5cut`, Lemma 7 above), and Lemma 6 (`discrete_reach_dichotomy_le_10`).

## 7. Computational observations (not proofs)

The script `verify/verify_asymmetric_7.py` (NumPy/SciPy, floating point, linear programming) checks examples. Its output is evidence about specific examples only; none of it is used in the proof of Theorem 1.

- *Theorem 1 examples:* on the cube, a cube with one corner cut off ($10$ vertices, $7$ facets), a tilted combinatorial cube, and $200$ random polytopes with at most $10$ vertices (fixed seed), the script finds $7$ illuminating directions with positive LP margin.
- *Observation A ($11$-gon configuration):* on the regular $11$-gon it builds supporting slopes for which every local constraint it checks allows $\rho(i) = i + 2$. The required height changes along the $11$ edges are all negative (sum $\le -4.0589$), so they cannot close up into the boundary of a convex body. This suggests that extending Theorem 1 past $10$ shadow vertices needs a global argument, not a local one. It is a heuristic observation, not a theorem.
- *Observation B:* an explicit $9$-vertex polytope (coordinates in the script) with $7$ shadow vertices and $\rho(i) = i + 2$, so for this $w$ no $3$ blocks of consecutive shadow vertices, each lit by one direction, cover the shadow boundary; here $L_S = 9.136317$.
- *Observation C:* a $6$-vertex polytope with $L_S(\Sigma) = 12.000000$ (floating point) for which the alternating shadow vertices lie on two non-parallel planes.

## 8. Formal verification and provenance

**Files.** `lean/Hadwiger7Challenge.lean` states the four theorems of Theorem 1 and Lemma 8 with `sorry`, using only Mathlib (`convexHull`, `interior`, `frontier`, `IsCompact`, `Convex`, `EuclideanSpace ℝ (Fin 3)`). `lean/Hadwiger7Solution.lean` restates them verbatim and proves them from `Solution/Asym7/*`.

**Provenance.** The Lean project has three parts.

1. The $34$ `.lean` files of the Lean formalization `hadwiger_3d_lean.tar.gz` shipped as an arXiv ancillary file with [AHZ26] ($13{,}725$ lines: `Challenge.lean`, `ChallengeAudit.lean`, `Solution.lean`, `Solution/Endgame.lean` and the folders `Solution/{Prelims, Spherical, John, SegmentFree, Polytope}`) are included byte-identical to that archive (checked with `diff -r` against the ancillary archive of arXiv v2 kept in the lab; we did not compare against v3). This includes the base theorem `Hadwiger3D.hadwiger_covering_3d_main` ($c(K) \le 8$), the short-arc lemma, the short-shadow theorem `exists_short_shadow_boundary`, and the illumination-to-covering step. This is the work of Aiger, Har-Peled and Žužić; their paper states that the formalization was produced with an AI harness. We redistribute it unchanged only so that the package builds; `lakefile.lean` differs from theirs only by the added libraries.
2. `Solution/Lassak/` ($3$ files, $3{,}083$ lines): from the lab's earlier record [Pul26b] (dual-face illumination criterion, reach-function tools).
3. `Solution/Asym7/` ($3$ files, $3{,}630$ lines) and `Hadwiger7Challenge.lean`, `Hadwiger7Solution.lean`: written for this record.

**Checks run for this record** (3 December 2026, Apple Silicon Mac, logs in `logs/`):

- `lake build Hadwiger7Challenge Hadwiger7Solution` from a clean project build (Mathlib from cache): success, 8746 jobs, 2 min 32 s wall time; the only `sorry` warnings are the four in `Hadwiger7Challenge.lean`.
- `lake env lean audit/Axioms.lean`: each of the four challenge theorems, the six statements of Section 6 and `Hadwiger3D.hadwiger_covering_3d_main` depends on axioms `[propext, Classical.choice, Quot.sound]`.
- `lake env lean audit/CompareModules.lean`: loads the challenge and solution modules in separate environments; all four theorems report `typesEqual=true solutionIsTheorem=true`.
- `python3 scripts/check_clean.py Solution`: no `sorry`, `admit`, `axiom`, `native_decide`, `set_option` or metaprogramming in the $37$ solution files.

## 9. Scope and limits

- Theorem 1 covers polytopes with at most $10$ vertices; content only for $8$–$10$ vertices. Whether every non-parallelepiped convex body in $\mathbb{R}^3$ has $c(K) \le 7$ remains open, as do polytopes with $11$ or more vertices, except where Lemma 8 or the low-mean-width statement applies.
- The proof depends on [AHZ26], which has not been refereed; its Lean formalization is checked by the Lean kernel, but the mathematics has not been reviewed by specialists to our knowledge. The same holds for this note: specialists have not reviewed it.
- Proposition 3 and Corollary 2 are short prose arguments, not formalised.
- Section 6 statements use project definitions that we have not independently audited against their prose descriptions. Section 7 is floating-point computation on examples.
- The text and the Lean code of `Solution/Asym7/` were produced with substantial help from AI systems; the author directed the work. The Lean kernel checks the formal proofs; the prose was checked against the Lean statements of the challenge file.

## 10. How to verify

```
cd lean
lake exe cache get              # Mathlib v4.33.1 oleans
lake build Hadwiger7Challenge Hadwiger7Solution     # about 3 min
lake env lean audit/Axioms.lean
lake env lean audit/CompareModules.lean
python3 scripts/check_clean.py Solution
cd .. && python3 verify/verify_asymmetric_7.py      # about 2 s
```

Expected: every `#print axioms` line ends `[propext, Classical.choice, Quot.sound]`; four lines `typesEqual=true solutionIsTheorem=true`; `CLEAN: 37 files`; the script ends `ALL AUDITS PASSED.` Runtimes are for an Apple Silicon Mac.

## References

- [AHZ26] D. Aiger, S. Har-Peled, G. Žužić, *Hadwiger's covering conjecture in three dimensions*, arXiv:2611.32334 (v3, 2026). Lean formalization in the arXiv ancillary files.
- [BK16] K. Bezdek, M. A. Khan, *The geometry of homothetic covering and illumination*, arXiv:1602.06040 (2016).
- [Bol60] V. G. Boltyanski, The problem of illuminating the boundary of a convex body, *Izv. Mold. Fil. Akad. Nauk SSSR* 10(76) (1960), 77–84 (as cited in [AHZ26]; not read).
- [Las84] M. Lassak, Solution of Hadwiger's covering problem for centrally symmetric convex bodies in $E^3$, *J. London Math. Soc.* (2) 30 (1984), 501–511, doi:10.1112/jlms/s2-30.3.501 (not read).
- [Lev55] F. W. Levi, Überdeckung eines Eibereiches durch Parallelverschiebung seines offenen Kerns, *Arch. Math.* 6 (1955), 369–370, doi:10.1007/BF01900507.
- [LT19] G. Livshyts, K. Tikhomirov, Cube is a strict local maximizer for the illumination number, *Discrete Comput. Geom.* (2019), doi:10.1007/s00454-019-00115-9; arXiv:1710.05070.
- [Mar87] H. Martini, Some results and problems around zonotopes, *Intuitive Geometry (Siófok 1985)*, Colloq. Math. Soc. János Bolyai 48 (1987), 383–418 (as cited in [BK16]; not read).
- [Pap99] I. Papadoperakis, An estimate for the problem of illumination of the boundary of a convex body in $E^3$, *Geom. Dedicata* 75 (1999), 275–285, doi:10.1023/A:1005056207406.
- [Pry23] A. Prymak, A new bound for Hadwiger's covering problem in $\mathbb{E}^3$, *SIAM J. Discrete Math.* 37 (2023), 17–24, doi:10.1137/22M1490314; arXiv:2112.10698.
- [Pul26a] A. R. Pullagurla, *Centrally symmetric $3$-polytopes with at most $12$ vertices are illuminated by three pairs of opposite directions*, Zenodo (2026), doi:10.5281/zenodo.24587487.
- [Pul26b] A. R. Pullagurla, *Hadwiger's covering problem for centrally symmetric bodies in $\mathbb{R}^3$: parallelepipeds need $8$ smaller homothets, every other body needs at most $6$ (Lean 4 verified)*, Zenodo (2026), doi:10.5281/zenodo.24734558.
- [SV24] W. R. Sun, B.-H. Vritsiou, *On the illumination of 1-symmetric convex bodies*, arXiv:2407.10314 (2024).
