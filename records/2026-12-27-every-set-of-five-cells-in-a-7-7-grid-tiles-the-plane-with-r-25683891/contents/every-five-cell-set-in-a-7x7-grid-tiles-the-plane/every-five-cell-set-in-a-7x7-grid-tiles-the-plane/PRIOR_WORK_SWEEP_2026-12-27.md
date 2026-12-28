# Literature search, 27 December 2026

Question: is there an earlier proof that every five-element subset of a 7x7 grid tiles the plane by translations,
rotations and reflections, or a result that implies it?

**Channels.** arXiv, OpenAlex (including the works citing Gruslys, Leader and Tan, doi:10.1112/plms/pdw017, and the later
works of its first author), Semantic Scholar, Crossref, zbMATH Open, TheoremSearch (theorem statements), Zenodo, DataCite,
Hexagon, a collection of 230 public Lean and proof repositories, GitHub repositories, code, issues and pull requests, and
a web search. The automated search returned 513 hits; no channel reported an error.

**Queries.** "five-cell animal tiles the plane"; "every 5-celled animal tile the plane"; "disconnected polyomino five cells
tiling the plane"; "five-element subset of the square lattice tiles Z^2"; "four-celled animal tiles the plane Coppersmith";
"tiling the plane with translates rotations reflections of a finite set of lattice points"; "pentomino tilings of the
plane". By hand: GitHub code, repository and issue search for "380490", "5-celled animal", "five-celled animal",
"5-cell animal" and "four-celled animal" (no relevant hit); web search for "5-celled animal" and "five-celled animal"
(no relevant hit).

**Read by hand.**

- MathOverflow question 380490 and Mathematics Stack Exchange question 3955595 (RavenclawPrefect), with all comments,
  through the Stack Exchange API on 27 December 2026. Both have no answers. The posts ask whether every five-cell animal
  tiles the plane, with or without reflections, and give the 7x7 statement as an example of a welcome computation. The
  author reports, in a comment on Mathematics Stack Exchange (28 December 2020), that every five-element subset of a 3x3
  square tiles the plane without reflections and that every five-element subset of a 4x4 square covers a 10x10 square,
  using rotations and translations. On MathOverflow a commenter suggested the 2x2 square plus one separate cell as a test
  case, and another commenter wrote that they thought they could prove that such animals tile the plane with translations
  and half turns; no proof is posted.
  The 2x2 square plus one cell, with all five cells inside a 7x7 box, is covered by the present theorem (with reflections).
- D. Coppersmith, Each four-celled animal tiles the plane, J. Combin. Theory Ser. A 40 (1985) 444-449: proves the
  four-cell case with translations and rotations only, and leaves five cells open.
- V. Gruslys, I. Leader, T. S. Tan, Tiling with arbitrary tiles (arXiv:1505.03697v2), Theorem 2: every nonempty finite subset
  of Z^n tiles Z^d for some d (by isometric copies). Not specific to d = 2.

- V. Chvatal, D. A. Klarner, D. E. Knuth, Selected combinatorial research problems (Stanford STAN-CS-72-292, June
  1972), Problem 9: asks whether every 4-celled and every 5-celled animal packs the plane.
- TheoremDB problem P2892 (status records R1311 and R1545, 1 August 2026: open; the second states that bounded-box
  enumeration alone does not answer the general question) and the contributions of M. Fröhlich with an AI agent, August
  2026 (read in a browser on 27 December 2026). Record R5575 proves the scalar-lifting reduction A = r + mB, the
  case M = dI of Lemma 1 of the paper; record R5548 gives the index-5 lattice criterion (a linear form mod 5 injective on
  A) and classifies the 5-subsets of F_5^2 by it; further records study mod-5 and mod-10 residue classes, a
  one-dimensional candidate {0,1,2,4,7} and torus exact covers. None claims that every five-element subset of a box
  tiles the plane. Both lemmas are credited in the paper.
- OEIS A094172 (J. Wild) and A162675 (D. Bevan): a(7) = 73,413 and 582,540, equal to the class and normalized-set
  counts of the paper.

**Findings.** No earlier proof of the 7x7 statement and no result implying it. The special cases of the two lemmas
recorded on TheoremDB and the two OEIS counts are credited. Hits on pentomino and polyomino tilings
concern connected tiles; hits named after the words "animal", "cell" or "tiling" in other sciences are unrelated. This is
not a claim of priority.
