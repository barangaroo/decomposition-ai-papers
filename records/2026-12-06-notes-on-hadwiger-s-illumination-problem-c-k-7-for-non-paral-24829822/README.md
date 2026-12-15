# Notes on Hadwiger's illumination problem: c(K) ≤ 7 for non-parallelepipeds K ⊂ ℝ³ with (4/5)Q₃ ⊆ A(K)+b ⊆ Q₃ or (9/10)Q₃ ⊆ A(½(K−K)) ⊆ Q₃ (Lean 4 verified), and bounds for bodies with a parallelotope line projection or smooth parallel sections

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829822.svg)](https://doi.org/10.5281/zenodo.24829822)

- **Read:** [hadwiger-illumination-notes.pdf](hadwiger-illumination-notes.pdf) · [web page](https://decomposition.ai/papers/hadwiger-illumination-notes/) · [Zenodo record](https://zenodo.org/records/24829822)
- **Cite:** [doi:10.5281/zenodo.24829822](https://doi.org/10.5281/zenodo.24829822) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Hadwiger & Illumination
- **Keywords:** Hadwiger covering problem, illumination, convex bodies, Banach-Mazur distance, John position, line projection, shadow boundary, Lean 4, formal verification, computer-assisted proof, exact rational arithmetic

## Abstract

Five results on Hadwiger's covering (illumination) problem; $c(K)$ is the least number of smaller positive homothets of a convex body $K$ covering $K$, equal to the illumination number $I(K)$. (A) Let $Q_3 = [-1,1]^3$, let $K \subset \mathbb{R}^3$ be a convex body that is not a parallelepiped, and $S = \frac{1}{2}(K-K)$. We prove in Lean 4 that $\partial K$ is illuminated by $7$ directions and $K$ is covered by $7$ homothets with one ratio $r \in (0,1)$ if $\frac{4}{5}Q_3 \subseteq A(K)+b \subseteq Q_3$ for some invertible linear $A$ and vector $b$, or $\frac{9}{10}Q_3 \subseteq A(S) \subseteq Q_3$, or $S$ satisfies an explicit John-position hypothesis with normalised mean half-width above $\frac{3}{2} - \frac{3}{2\cdot 10^8}$; on paper this gives $c(K) \le 7$ when the Banach–Mazur distance to $Q_3$ is at most $\frac{10}{9}$. (B) A $10$-vertex integer polytope whose $7$-vertex shadow boundary needs $4$ illuminated arcs but has exact $\|\cdot\|_S$-length below $7.8374 < 8$ (exact arithmetic, two programs), and a proof that every admissible shadow boundary of the circular cylinder has length exactly $2\pi + 4 > 10$, so the shadow-boundary length argument of Aiger, Har-Peled and Žužić cannot give $7$ directions for it. (C) If a line projection maps a convex body $K \subset \mathbb{R}^d$ onto a $(d-1)$-polytope with $m$ vertices, $S_0$ of them with one-point fibres, then $I(K) \le 2m - |S_0| + 2\tau(G[S_0])$; for a parallelotope image $I(K) \le 2^d$, and $I(K) \le 2^d - 1$ if no vertex fibre is a point and $K$ is not a parallelotope. (D) A convex body in $\mathbb{R}^4$ whose sections at all intermediate heights are smooth satisfies $I(K) \le 16$. (E) A $4$-polytope with $I = 13$ whose lower fibre endpoints along every line need $9$ directions. (C)–(E) and the cylinder are proved on paper, not formalised. Preprint, not peer reviewed.

**Background.** Hadwiger (1957) and Gohberg–Markus (1960) conjectured $c(K) \le 2^d$; Aiger, Har-Peled and Žužić (arXiv:2611.32334) proved $c(K) \le 8$ in $\mathbb{R}^3$, and $c(K) \le 7$ for all non-parallelepipeds in $\mathbb{R}^3$ is open. Livshyts and Tikhomirov (doi:10.1007/s00454-019-00115-9) proved $c(K) \le 2^n - 1$ in a non-explicit neighbourhood of the cube; our earlier record doi:10.5281/zenodo.24763703 gave $\frac{19}{20}$, $\frac{39}{40}$ and $\frac{3}{2} - 10^{-12}$ in $\mathbb{R}^3$. For line projections with no one-point fibres, Boltyanski and Soltan proved $I(K) \le 2I(\pi K)$ (as stated in Barg's 2016 notes); Sun and Vritsiou (arXiv:2407.11331) treat $1$-unconditional bodies; Wu and Zhou (doi:10.55016/ojs/cdm.v14i1.62685) proved $c \le c(T) + c(B)$ for convex hulls of two compact convex sets (of any dimension) in parallel hyperplanes, which does not cover the smooth-section class (an example is given). We searched arXiv, Crossref, Semantic Scholar citers of Livshyts–Tikhomirov, Zenodo and the web on 4–5 December 2026 (OpenAlex citer lists could not be retrieved: 21 requests on 5 December 2026 returned HTTP 429; Semantic Scholar citer lists were screened instead) and found no earlier statement of these results; this is not a claim of priority.

**Method.** (A) follows the construction of Livshyts and Tikhomirov as made explicit in our earlier record, with a sharper localisation ($\eta = \frac{13}{50}$), a four-corner estimate at $r = \frac{41}{100}$ and a contraction factor $\frac{97759}{101150}$; the mean-width case uses a reflection argument with $100$ nested spherical caps. (C) uses one direction from each one-point fibre to an interior point and two steep directions over a vertex cover, with a compactness argument for the slope. (D) uses the tilting of an end's illuminating directions towards the other end from Wu and Zhou (Lemmas 3.3–3.4 of doi:10.55016/ojs/cdm.v14i1.62685); what is new is the smooth-section condition, which gives a margin uniform in the height, and four horizontal directions for the case of two lower-dimensional ends; the bound $16$ uses $c \le 8$ in $\mathbb{R}^3$. For convex hulls of finitely many compact convex sets in any position, Wu–Zhang–He (arXiv:2104.08868, Theorem 1) give $c(\operatorname{conv}(K_1 \cup \dots \cup K_p)) \le \sum c(K_i)$ (see also Wu–Lv–Zhang–He, doi:10.7153/mia-2022-25-22); the example in the note is not such a hull. Cones and double cones: Wu–Xu (doi:10.1186/s13660-018-1785-9).

**Verification.** Lean 4 v4.33.1 with Mathlib v4.33.1: `lake build Hadwiger3DC7Challenge Hadwiger3DC7Solution` and `lake env lean Hadwiger3DC7Audit.lean`; the six statements use Mathlib definitions only, the audit checks in the kernel that each proof has exactly the type of its statement, and `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`. Python scripts (standard library, exact integer/rational arithmetic, every reported check an assertion, mutation tests that must fail) check the polytope of (B) twice and the polytope of (E) twice (facets and extreme rays; an independent exact simplex method on vertex cones). Logs of a fresh run from the archive are included; runtimes are minutes for the Lean build with the Mathlib cache and under 30 s for each script on an Apple M5 Max.

**Scope and limits.** The Lean hypotheses are concentric cube sandwiches and an explicit John position, narrower than a Banach–Mazur condition; the Banach–Mazur corollary, the cylinder, (C), (D), (E)'s reduction and the doubling lemma are proved on paper and checked by internal review only. The equality case of (C) when $S_0 \ne \emptyset$ has a perfect matching is open. Several classical sources are cited as stated in later papers and were not read. Most of `lean/Solution/` is byte-identical to the Lean ancillary files of arXiv:2611.32334v2 (listed by arXiv under CC BY 4.0; redistributed unmodified with attribution). Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work. Reserved DOI 10.5281/zenodo.24829822.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hadwiger-illumination-notes-v1.zip](hadwiger-illumination-notes-v1.zip) | 372,617 | `136dc761bc41d4b2e1f410d094940d00` |
| [hadwiger-illumination-notes.pdf](hadwiger-illumination-notes.pdf) | 171,507 | `1ff13eaa9d868544103028a16362daec` |

## How to cite

```bibtex
@misc{pullagurla_hadwiger_illumination_notes,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Notes on Hadwiger's illumination problem: c(K) ≤ 7 for non-parallelepipeds K ⊂ ℝ³ with (4/5)Q₃ ⊆ A(K)+b ⊆ Q₃ or (9/10)Q₃ ⊆ A(½(K−K)) ⊆ Q₃ (Lean 4 verified), and bounds for bodies with a parallelotope line projection or smooth parallel sections},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829822},
  url          = {https://doi.org/10.5281/zenodo.24829822}
}
```
