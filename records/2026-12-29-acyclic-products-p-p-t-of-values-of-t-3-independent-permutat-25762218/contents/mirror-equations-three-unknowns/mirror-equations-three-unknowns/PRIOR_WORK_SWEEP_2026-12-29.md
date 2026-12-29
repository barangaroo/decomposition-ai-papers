# Literature search, 29 December 2026

Question: is there an earlier proof that, for systems of equations in t ≥ 3 unknowns drawn from t different
permutations of a finite group (an unknown may occur in several equations, no cycle of equations), the number of
solutions with distinct values per permutation is at least (1 − o(1)) times the average when the squared component
sizes sum to o(N); or of the pairwise independence of unknowns in such systems, the bound with many forbidden
values without symmetry, the component-size-free bound, or the exact counts for two equations?

**Channels.** arXiv; OpenAlex (with Crossref fallback), including the works citing Cogliati, Dutta, Nandi, Patarin
and Saha, EUROCRYPT 2023 (doi:10.1007/978-3-031-30634-1_16) and the later works of its authors; zbMATH Open;
TheoremSearch; Zenodo (by relevance, and by newest records for "mirror theory" and "mirror theorem" Patarin, run
again by hand on the day of release); DataCite (figshare, ResearchGate and other repositories); the Hexagon
preprint server; GitHub (repositories, issues and pull requests, including the repository of the aicr.info
archive and anthropics/crypto-notes, whose public history has a single commit, the one cited); and about 230
public Lean and proof repositories. Queries, by label and by object: "mirror theory more than two unknowns
hypergraph", "sum of three permutations beyond birthday", "mirror theory linear condition", "equations in more
than two unknowns permutations", "public permutation inverse queries beyond birthday", "Generalized mirror theory
conjecture". The automated sweep returned 729 hits with no channel errors; the plausible hits were read.

**Findings.**

- Note 000108 of anthropics/crypto-notes (commit a9d52cd52f439085d5bcb306a8c318cd258878e9): equations in two
  unknowns in every finite group under the cubic condition (Theorem 1.2), the random-set theorem (Theorem 3.1),
  failure of the linear condition over bit strings (Remark 5.5 and Section 5.2), and the observation that its
  theorem covers equations in more than two unknowns when no two equations share an unknown (Remark 6.5(b)).
- AICR archive, "Generalized Mirror Theory Conjecture" (https://aicr.info/c/0002/index.html): approximate linear
  condition for pairwise systems over bit strings; no treatment of more than two unknowns.
- Cogliati, Dutta, Nandi, Patarin and Saha, EUROCRYPT 2023: Open Problem 5 asks for equations in more than two
  unknowns (as cited in Note 000108; abstract read). The paper of Cogliati, Jha, Naccache, Nandi and Saha below,
  which cites it, treats such equations; the automated sweep did not surface it.
- Chakraborty and Saha, CRYPTO 2025 (doi:10.1007/978-3-032-01901-1_14) and Bhaumik, ePrint 2026/2940: equations
  in two unknowns among several permutations, and pairwise differences over abelian groups (abstracts read).
- Zenodo and GitHub: no record, repository, issue or pull request on mirror theory with equations in three or more
  unknowns.
- Found after the sweep (pointed out by a referee, then read): Cogliati, Jha, Naccache, Nandi and Saha, ASIACRYPT
  2025 (doi:10.1007/978-981-95-5018-0_18; full version captured 14 November 2026). Acyclic partite linear systems over
  finite fields with t ≥ 3 unknowns per equation, classes, distinctness within classes and forbidden values. Their
  Propositions 1 and 3 give pairwise uniformity for such linear systems (Theorem 1 of the paper in that case); their
  Theorem 1 bounds the number of solutions with a first-order error, up to about N^(3/4) equations for t = 3. It does
  not give the second-order bound of Theorem 2, its range of order N, or general finite groups. The automated sweep
  did not return it.
- Kothari, Mori, O'Donnell and Witmer, arXiv:1701.04521v1, Theorem 5.12 and equation (8): planted distributions on
  constraint graphs; a referee notes that Theorem 1 can be derived from them.
- No work found proves Theorem 2 or the other results beyond what is credited above.

This is a record of what was searched, not a claim of priority.
