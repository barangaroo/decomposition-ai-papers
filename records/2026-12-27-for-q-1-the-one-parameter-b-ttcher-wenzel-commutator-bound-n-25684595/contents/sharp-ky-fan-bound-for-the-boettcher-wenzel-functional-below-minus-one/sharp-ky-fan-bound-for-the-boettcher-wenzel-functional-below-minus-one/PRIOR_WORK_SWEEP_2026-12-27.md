# Literature search, 27 December 2026

Question: is there an earlier proof that, for every q < −1, every n ≥ 2 and all complex n × n matrices A, B,
Re⟨BA − AB, BA − qAB⟩ ≤ c(q) (s₁(A)² + s₂(A)²) ‖B‖_F², with c(q) = (1 + q + √(2(1 + q²)))/2?

**Channels.** arXiv, OpenAlex (with Semantic Scholar and Crossref fallback), works citing
arXiv:2612.35172 and doi:10.1016/j.laa.2022.09.022, later works of the first authors of both, zbMATH Open,
TheoremSearch (theorem statements), Zenodo, DataCite (figshare, ResearchGate and other repositories), the
Hexagon preprint server, the Palomar registry, GitHub (repositories, code, issues and pull requests, including
public trackers of AI-produced mathematics) and a collection of 230 public Lean and proof repositories.
One automated sweep returned 557 hits and no channel reported an error. Zenodo was also searched directly
(most recent records for "Böttcher Wenzel", "Ky Fan" commutator, "one-parameter Böttcher").

**Queries.** "one-parameter Böttcher-Wenzel inequality"; "Böttcher-Wenzel inequality Ky Fan norm";
"commutator Frobenius norm two largest singular values"; "Re <BA-AB, BA-qAB> inequality";
"generalized commutator inequality negative parameter"; "sharp commutator estimate Ky Fan 2-norm".

**Read by hand.**

- D. Chruściński, G. Kimura, H. Ohno, T. Singal, arXiv:2208.10005v1: Theorem 1 (n = 2 or A normal) and the
  conjecture for all matrices stated after it.
- J. Nicolas, Hexagon preprint 2612.00073v1 (30 November 2026): (1.1), (1.2), (1.5), (1.6), Theorem 1.4
  (the bound for q ≥ −1), Table 1, Corollary 10.7 and the Open questions on pp. 45–46. Item 2, (10.19), is
  the question answered here; the preprint states it as open. No later version was found (checked 27 December 2026).
- T. Suzuki, arXiv:2612.35172v1 (21 December 2026): Theorem A (the Frobenius form for all real q) and §11,
  p. 35, which says that the form with the two largest singular values follows for q < −1 when rank A ≤ 2 or
  for orthogonal sums of such matrices, and that the proof does not extend directly. Only v1 exists.
- Z. He, World Research State preprint WRS-P003638 v1: Theorem 1, the bound for each fixed q < −1 in an
  operator-norm neighbourhood of E₁₂, with a radius independent of n.

- lefttosolve2/open-math-agents, pull request 141891 (merged 3 December 2026), `proofs/arxiv-2208.10005.lean` at
  commit 867a409: theorem `QBW.final`, a Lean 4 statement and proof of the Frobenius form
  Re⟨BA − AB, BA − qAB⟩ ≤ c(q)‖A‖_F²‖B‖_F² for every real q and every n. Statement read; not recompiled. It does
  not contain the form with s₁(A)² + s₂(A)². (Found by the first referee; not in the automated sweep.)

**Other hits, judged from titles and abstracts.** Earlier Zenodo records of J. Nicolas on special classes (weighted partial
permutations, nilpotent weighted shifts, 3 × 3 nilpotent matrices, square-zero matrices) are summarized in his
2612.00073v1 and concern special classes. Works on the weighted Böttcher–Wenzel inequality (Mayumi–Kimura–Ohno,
Fang–Cheng, Suzuki arXiv:2611.28196, Liu, Shikunov), on Nobori's three-matrix generalization (Nobori;
Shi–Zhang), on the q-deformed commutator ‖AB − qBA‖ (Chruściński–Kimura–Ohno–Singal; Nobori; a Zenodo record
on traceless matrices), and on stability at q = 1 (Xu) treat other functionals or parameters. GitHub tracker
issues on the Chruściński–Kimura–Ohno–Singal paper concern the traceless q-deformed commutator ‖AB − qBA‖, a
different statement. TheoremSearch and the Lean collection returned no statement of the inequality.

**Finding.** No earlier proof of the bound with s₁(A)² + s₂(A)² for all q < −1 and all matrix sizes was found.
This is not a claim of priority.
