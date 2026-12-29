# Literature search for the version 2 additions, 30 December 2026

Question: is there an earlier proof of (a) an upper bound of the form C·max(N/ξ², √N) for the mirror threshold in
groups with an elementary abelian ℓ-subgroup of order at least √N, such as (Z/ℓ²Z)^r of unbounded rank
(Corollary 2.4); (b) a closed form for the probability that k random lines of a subgroup F_Q² of a finite group are
pairwise disjoint, or explicit violations of the mirror inequality in (Z/4Z)^6, (Z/4Z)^8, (Z/9Z)^4, (Z/9Z)^6 or
(Z/25Z)^4 (Proposition 2.5); (c) a lower bound for the number of solutions with non-equations and forbidden values
of order N (Theorem 5)?

**Channels.** The same automated channels as on 29 December 2026 (arXiv; OpenAlex with Crossref and Semantic
Scholar fallback; zbMATH Open; TheoremSearch; Zenodo; DataCite; the Palomar registry; the Hexagon preprint server;
trackers of AI-assisted results on GitHub; GitHub repositories, code and Lean repositories; about 230 public proof
repositories offline). Queries: "mirror theory non-equations forbidden values lower bound", "mirror theory
homocyclic group", "random lines finite plane pairwise disjoint probability generating function", "extended mirror
theory non-equations", "number of solutions system of equations and non-equations distinct values group". The sweep
returned 600 hits with no channel errors; its citing-works channel fell back to an unrelated listing and was
disregarded. By hand on the same day: the Zenodo API sorted by newest for "mirror theory", "mirror non-equations"
and "Patarin mirror", and GitHub repository and issue search for "mirror theory" and "mirror theory non-equations".

**Findings.**

- Note 000108 of anthropics/crypto-notes (commit a9d52cd52f439085d5bcb306a8c318cd258878e9): Theorem 6.3 and
  Corollary 6.4 give the bound for non-equations in its setting, exp(−3.2v/N)(N)_p/N^e under ξ_max²p ≤ N/8 and
  v ≤ N/2; Theorem 5 of this paper runs its argument on the conditioned chain of Theorem 3. Its Section 6.3 cites
  extended mirror theory and Open Problem 1 of Cogliati, Dutta, Nandi, Patarin and Saha.
- Cogliati, Dutta, Nandi, Patarin and Saha, EUROCRYPT 2023 (doi:10.1007/978-3-031-30634-1_16; full version ePrint
  2022/686): Open Problem 1 asks for a lower bound on the number of solutions of a system of equations and
  non-equations (read in the full version).
- Cogliati, Dutta and Nandi, "Proof of Mirror Theory for any ξ_max" (2022, Semantic Scholar record): bit strings;
  no homocyclic groups, no closed form for random lines.
- Version 1 of this record (doi:10.5281/zenodo.25763152).
- No other hit concerns mirror theory in groups other than bit strings, random lines of F_Q² in a group, or
  non-equations with large forbidden sets; the remaining hits are unrelated uses of the word "mirror".

We found no earlier proof of Corollary 2.4 or Proposition 2.5. Theorem 5 is not claimed as new in method. This is
not a claim of priority.
