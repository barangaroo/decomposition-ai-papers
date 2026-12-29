# Literature search, 29 December 2026

Question: is there an earlier proof of (a) the range of Patarin's mirror inequality in cyclic groups or in finite
abelian groups other than bit strings, (b) the failure of the condition ξ_max·p = o(N) for an approximate version
in cyclic groups, or (c) a lower bound for the number of solutions with many more than √N forbidden values and p
of order N?

**Channels.** arXiv; OpenAlex (with Crossref fallback), including the works citing Cogliati, Dutta, Nandi, Patarin
and Saha, EUROCRYPT 2023 (doi:10.1007/978-3-031-30634-1_16); zbMATH Open; TheoremSearch; Zenodo (search by
relevance and by newest records for "mirror theory", "mirror theorem" and "Patarin", run again by hand on the day
of release); DataCite (figshare, ResearchGate and other repositories); the Hexagon preprint server; GitHub
(repositories, code, issues and pull requests, and the commit history and issues of anthropics/crypto-notes); and
a collection of about 230 public Lean and proof repositories. Queries, by label and by object: "mirror theory
cyclic group", "mirror theory forbidden values public permutation", "On the number of restricted solutions to
constrained systems", "pairwise distinct translates cyclic group falling factorial", "Generalized mirror theory
conjecture". The automated sweep returned 730 hits with no channel errors; every plausible hit was read.

**Findings.**

- Note 000108 of anthropics/crypto-notes (commit a9d52cd52f439085d5bcb306a8c318cd258878e9, the latest commit of
  the note on 29 December 2026): mirror inequality in every finite group, for p at most N, when the cubes of the sizes
  of the components with at least two unknowns sum to at most N/8 (Theorem 1.2); exact and approximate range over bit strings (Theorem 1.3, Remark 5.4); failure of
  the linear condition over bit strings (Remark 5.5 and the paragraph after it); forbidden values up to O(√N) (Corollary 3.2); the two
  questions answered here are in its Section 7. No later note or issue in the repository treats cyclic groups or
  large forbidden sets.
- AICR archive, "Generalized Mirror Theory Conjecture" (https://aicr.info/c/0002/index.html): stated over bit
  strings; the forest form, read without the assumption q = o(N^(1/2)) stated before it, asks for an error factor
  tending to 1 when q·ξ_max = o(N).
- Cogliati, Jha, Naccache, Nandi and Saha, ASIACRYPT 2025 (doi:10.1007/978-981-95-5018-0_18; ePrint 2024/1163):
  restricted solutions of systems from specific constructions, security up to about N^(3/4) queries for them;
  abstract read only; not compared.
- Cogliati, Dutta, Nandi, Patarin and Saha, EUROCRYPT 2023: proof over bit strings under a condition of the
  form ξ_max²·p ≤ N/12, for components up to order N^(1/4)/√(log N); its citing works (OpenAlex) contain no treatment of cyclic groups.
- Zenodo and GitHub: no record or repository on mirror theory in cyclic groups or with large forbidden sets.
- No work found proves Theorems 1, 2 and 4 or Theorem 3(2)–(4); a common-cap version of Theorem 3(1) and a weaker
  version of Corollary 3.6 follow from the Lean formalization of Note 000108 (paper, Section 1.2).

This is a record of what was searched, not a claim of priority.
