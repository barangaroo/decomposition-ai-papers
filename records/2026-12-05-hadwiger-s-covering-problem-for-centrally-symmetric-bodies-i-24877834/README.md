# Hadwiger's covering problem for centrally symmetric bodies in ℝ³: parallelepipeds need 8 smaller homothets, every other body needs at most 6 (Lean 4 verified), with an application to six smaller balls in three-dimensional normed spaces

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v5 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877834.svg)](https://doi.org/10.5281/zenodo.24877834)

- **Read:** [three_pairs_symmetric_3d.pdf](three_pairs_symmetric_3d.pdf) · [web page](https://decomposition.ai/papers/three-pairs-symmetric-3d/) · [Zenodo record](https://zenodo.org/records/24877834)
- **Cite:** [doi:10.5281/zenodo.24877834](https://doi.org/10.5281/zenodo.24877834) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** Hadwiger covering problem, illumination, convex bodies, centrally symmetric, homothetic covering, shadow boundary, Lean 4, formal verification, normed spaces, Borsuk partition problem, Boltyanski–Gohberg conjecture

## Abstract

Let $K \subset \mathbb{R}^3$ be a compact, convex, centrally symmetric body with nonempty interior. This record proves that if $K$ is not a parallelepiped, then $K$ is illuminated by three pairs of opposite directions $\{\pm d_1, \pm d_2, \pm d_3\}$; equivalently, $K$ is covered by $6$ smaller positive homothetic copies $\lambda K \pm v_i$ ($i = 1, 2, 3$) with one ratio $\lambda \in (0,1)$. Hence $c(K) \le 6$, and $c_\pm(K) = 6$ since no convex body in $\mathbb{R}^3$ is illuminated by two opposite pairs. Every parallelepiped has $c(K) = 8$. Formal proof in Lean 4; preprint, not peer reviewed.

**New in version 5.** Theorem 3 records a consequence in a three-dimensional real normed space with unit ball $B$: a centrally symmetric compact convex set $A$ of diameter $D > 0$ is covered by six closed balls of a common diameter smaller than $D$, unless $A$ and $B$ are homothetic parallelepipeds, in which case eight sets of diameter smaller than $D$ are necessary and sufficient. Hence $A$ can be divided into at most $6$ parts of smaller diameter, and into $8$ (not fewer) exactly in the parallelepiped case. If $B$ is not a parallelepiped, this follows at once from the main theorem applied to $B$, because $A$ lies in a ball of radius $D/2$. If $B$ is a parallelepiped (the maximum norm on $[-1,1]^3$) and $A \ne [-1,1]^3$ after normalisation to $D = 2$, then $A$ misses an opposite pair of corners $\pm v$ at some distance $\delta \in (0,1]$, and six explicit balls of radius $1 - \delta/2$ centred at $(\delta/2)s$, $s$ a mixed sign vector, cover $A$. Proposition 4 shows this radius is attained: the cube cut by the slab $|x_1+x_2+x_3| \le 3(1-\delta)$ needs radius $1 - \delta/2$ in any covering by six balls, even with unequal radii. Corollary 5 (paper only): a bounded centrally symmetric set $S$ can be divided into at most $6$ parts of smaller diameter unless its closed convex hull and $B$ are homothetic parallelepipeds, and then exactly $8$ parts are needed. If $\bar S$ is read as the closed convex hull, this is the three-dimensional centrally symmetric case of the conjecture below; we do not claim that reading, since "completion" can also mean a diametrically complete superset.

**Background.** The illumination formulation goes back to Hadwiger's note Ungelöste Probleme Nr. 38 (Elem. Math. 15 (1960), 130–131) and to Boltyanski (1960); we thank Marek Lassak for pointing out Hadwiger's note. Hadwiger's problem also asks whether parallelepipeds are the only bodies needing $2^n$ homothets. Lassak (1984, doi:10.1112/jlms/s2-30.3.501) proved $c(K) \le 8$ for centrally symmetric $K \subset \mathbb{R}^3$ (by $4$ pairs of opposite directions, as reported by Sun and Vritsiou, arXiv:2407.11331), and asked whether pairs of opposite directions also suffice in higher dimensions (as reported by Sun and Vritsiou, arXiv:2407.10314 and arXiv:2407.11331). Sun and Vritsiou (arXiv:2407.11331, Theorem 1) proved the bound $6$, with $3$ opposite pairs, for 1-unconditional non-parallelepipeds in $\mathbb{R}^3$; the main theorem extends it to all centrally symmetric bodies. The bound $6$ was also known for zonotopes and belt bodies, bodies of constant width and cap bodies (including the centrally symmetric cap bodies of Ivanov and Strachan, arXiv:2007.09765). Livshyts and Tikhomirov (doi:10.1007/s00454-019-00115-9) showed that non-symmetric bodies near the cube can need $7$. For the normed-space corollary: Boltyanski and Gohberg conjectured that every bounded set in an $n$-dimensional normed space can be divided into $2^n$ parts of smaller diameter, with equality if and only if $\bar S$ and the unit ball are homothetic parallelepipeds, $\bar S$ being "the completion of the convex hull of $S$" (statement as given by Wang, Xue and Zong, arXiv:2210.06264, Section 1; published in Bull. London Math. Soc., doi:10.1112/blms.12919); the conjecture is open for $n \ge 3$. For centrally symmetric sets the inclusion $b(S) \le b(B) \le c(B)$ (Zong, arXiv:2001.03720, Section 4) and Lassak's theorem give $8$ in dimension three. We found no earlier proof of the bound $6$ for all centrally symmetric non-parallelepipeds (arXiv and OpenAlex, including the 58 works citing Lassak 1984 then listed, searched 2 December 2026), and no earlier statement of Theorem 3 (arXiv, Zenodo, web, and the 51 works citing Lassak 1984 listed by Semantic Scholar, searched 5 December 2026); this is not a claim of priority.

**Method.** The key step (Theorem 1) is a sharp shadow-boundary statement: for a segment-free direction $w$, if the shadow boundary $\Sigma(K,w)$ has $K$-length less than $12$, then two opposite pairs $\{\pm u_1, \pm u_2\}$ illuminate $\Sigma(K,w)$. The cube $[-1,1]^3$ with $w = (1,1,1)/\sqrt{3}$ has $K$-length $12$ and no such pair, so the constant $12$ cannot be raised. Theorem 2 follows by combining Theorem 1 with the short-shadow-boundary theorem of Aiger, Har-Peled and Žužić (arXiv:2611.32334), who proved $c(K) \le 8$ for every convex body in $\mathbb{R}^3$. Theorem 3 uses Theorem 2 for the unit ball and an elementary coordinatewise cover of the cube.

**Verification.** The four statements of Theorem 2 (three-pair illumination, the $6$-homothet covering in origin-symmetric and arbitrary-center forms, and the two-pair lower bound) are proved in Lean 4 (v4.33.1, Mathlib v4.33.1) with no `sorry`; an included check confirms each proved theorem has exactly the kernel type of the stated one. The new file `CubeCover.lean` proves, in the maximum metric on $\mathbb{R}^3$, the six-ball cover of the cube points at distance at least $\delta$ from $\pm(1,1,1)$, and the exact minimum common radius $1 - \delta/2$ for the slab example. `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound` for every theorem. Commands: `cd lean && lake exe cache get && lake build LassakChallenge LassakSolution CubeCover`, then `lake env lean audit/Axioms.lean`. A separate numerical audit (`python3 verify/verify_theorem.py`, 43 to 265 s depending on machine load) is not part of the proof.

**Scope and limits.** The reduction of Theorem 3 from an arbitrary three-dimensional norm to the two formal statements, the eight-set lower bound for the parallelepiped, the diameter and six-vertex statements of Proposition 4, and Corollary 5 are proved on paper, not formalised. The numerical audit does not test Theorem 3. The radius in the parallelepiped case depends on $\delta$, so there is no uniform ratio below $1$ in that case. Theorem 3 assumes central symmetry; for non-convex sets it applies to the closed convex hull. We could not read Lassak (1984) or the Boltyanski–Gohberg book. The general non-symmetric case is not addressed. Specialists have not reviewed the note. Lean file names use "lassak" as a project label only.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [three_pairs_symmetric_3d.zip](three_pairs_symmetric_3d.zip) | 436,575 | `9e82a53e6f99c039e7e67ff33dd236d2` |
| [three_pairs_symmetric_3d.pdf](three_pairs_symmetric_3d.pdf) | 155,569 | `3f8b111e09d95550741894435bb30afc` |

## How to cite

```bibtex
@misc{pullagurla_three_pairs_symmetric_3d,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Hadwiger's covering problem for centrally symmetric bodies in ℝ³: parallelepipeds need 8 smaller homothets, every other body needs at most 6 (Lean 4 verified), with an application to six smaller balls in three-dimensional normed spaces},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v5},
  doi          = {10.5281/zenodo.24877834},
  url          = {https://doi.org/10.5281/zenodo.24877834}
}
```
