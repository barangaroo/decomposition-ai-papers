# Prior-work search for version 3, 24 December 2026

Question: are there upper bounds on $H_d$ (all convex bodies) or $H_d^s$ (centrally symmetric
bodies) in dimensions 5 to 15 or 20, or asymptotic bounds, smaller than those of this note,
stated anywhere after version 1 (2 December 2026) or before it?

## Automated search (one script, 24 December 2026, 0 channels with errors, 380 hits)

Queries: "Hadwiger covering problem upper bounds dimension 5"; "illumination number upper bound
high dimension"; "covering a convex body by smaller homothets explicit bound"; "Hadwiger covering
conjecture". Source papers for citing-work and later-work searches: arXiv:2609.23913 (Gorodzha)
and arXiv:2404.00547 (Arman, Bondarenko, Prymak).

Channels: arXiv API; OpenAlex (with Crossref and Semantic Scholar fallbacks), including the works
citing the two source papers and the later works of their first authors; TheoremSearch (theorem
statements); zbMATH Open; Zenodo; GitHub (repositories and forks, Lean repositories with their
READMEs, code and Markdown files).

Relevant hits and verdicts:

- GitHub, truth-mines/hadwiger-covering-bounds (T. Tanaka; created 3 December 2026): states
  H_5 <= 496, H_6 <= 1319, H_7 <= 3329, H_8 <= 8073 and an asymptotic bound
  2^(d-1) d (log d + log log d + O(1)). Smaller than this note for d = 5..8 and asymptotically.
  Read at commits c6531a0647a99cfd1dbe7b1cdbb2aef1da65ee68 (3 December 2026, 09:51 UTC) and
  667f3487889c2308f52cbf2cd211b7db48b41323 (09:59 UTC). Not peer reviewed; no proof assistant;
  the manuscript is not in the repository. Credited in version 3.
- GitHub, egor1729/hadwiger-lean (Y. Gorodzha's Lean formalization of arXiv:2609.23913; README
  read at commit 5ba13dd5d848a3235327aa4418ac95585fcca753): H_d <= 2^d (d log d + d log log d + 23 d)
  for large d. Linear coefficient 23, larger than this note's 1; no explicit values. Not smaller.
- arXiv:2612.29233 (Fu, Li, 17 December 2026): the abstract mentions "an exponential improvement
  in the upper bound for Hadwiger's covering problem" obtained from entropy inequalities; it states
  no value in dimensions 5 to 20. Only the abstract was read.
- arXiv:2611.32334 (Aiger, Har-Peled, Zuzic): dimension 3 only. arXiv:2404.00547 (ABP), arXiv:1811.08962
  (Prymak, Shepelska): older bounds, already compared in versions 1 and 2.
- S. Wu, Math. Inequal. Appl. 17 (2014), doi:10.7153/mia-17-93: read (full text). Corollaries 16-17
  bound c(K) by blocking numbers; no bound 3^n - 3 stated.
- Other hits (covering arrays, covering codes, graph minors, Hadwiger-Nelson problem, unrelated
  physics and biology records): not relevant.

## Searches by hand (24 December 2026)

- Zenodo API, titles containing: Hadwiger (all 25 records listed); illumination; illuminating;
  homothetic; homothets; phrase "Hadwiger covering". Relevant:
  - A. Uyar, doi:10.5281/zenodo.24852143 (5 December 2026, 03:13 UTC): states H_5 <= 403,
    H_6 <= 1091, H_7 <= 2760, H_8 <= 6780 and H_5^s <= 233, H_6^s <= 724, H_7^s <= 2182,
    H_8^s <= 6130 (Theorem 1.1(2)). Smaller than this note for d = 5..8, both columns. PDF read;
    not peer reviewed. Credited in version 3.
    The record links (isSupplementedBy) the GitHub folder
    https://github.com/aliuyar1234/verified-math-bounds/tree/main/141-hadwiger-covering-4d (first
    commit 5 December 2026, 03:09 UTC): verify_r1.py, verify_r2.py, PAPER.tex, two review reports and
    a Lean project proving H_4 <= 92. README, LEAN_STATUS.md and verify_r2.py read as text at commit
    85971c2db244a4109f904b40114bf547c58917c4, not run. The bounds in dimensions 5 to 8 are not
    formalized (two Lean lemmas evaluate 724 and 2,182 arithmetically).
  - C. Pieck, doi:10.5281/zenodo.24806975 (4 December 2026): H_5^s <= 266. Larger than 240.
  - Records on dimension 3 or 4, constant-width bodies, simplices or special classes: not about
    the bounds of this note.
- GitHub repository search: "hadwiger covering", "hadwiger illumination", "illumination conjecture
  convex", "Hadwiger covering problem". No further repository with bounds in dimensions 5 to 20.
- arXiv API, newest first: "Hadwiger" and "covering"; "illumination" and "convex bodies";
  abstracts with "illumination number"; abstracts with "Hadwiger's covering". No paper after
  3 December 2026 with bounds in dimensions 5 to 20.
- Hexagon preprint catalogue (hexagonmath.org), search terms: Hadwiger, illumination,
  illuminating, homothets, covering, Prymak, Tanaka. No entry with bounds in dimensions 5 to 20.
  The catalogue search matches words in titles and abstracts and its result pages could not be
  paged, so entries may have been missed.
- OpenAlex, arXiv and Zenodo title searches for the manuscript named in Tanaka's repository
  ("Improved Asymptotic and Finite-Dimensional Upper Bounds for Hadwiger's Covering Problem"):
  not found.

## Verdict

For d = 5..8, the bounds of this note on H_d and H_d^s are not the best known: smaller bounds were
stated by Tanaka (GitHub, 3 December 2026) and Uyar (Zenodo, 5 December 2026), both unrefereed and
not checked by us. Tanaka's asymptotic bound, if correct, is smaller than both asymptotic corollaries
of this note. For d, n in {9, ..., 15, 20} no smaller explicit bound was found. This is a report of
our searches, not a claim of priority.
