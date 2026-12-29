# Search for earlier work, 30 December 2026

Question searched: for a fixed finite abelian group G and fixed h, is the least size of an additive basis of order h (or a restricted one, or a g-additive basis in the sense of Li and Yip, arXiv:2509.24034) of the Cartesian power G^n known to be (1+o(1)) times the counting bound as n → ∞, for any G other than Z_2; and is the limit of ν_g(G^n)/(√g |G|^{n/2}) asked for in Section 5, Open Question (2) of arXiv:2509.24034v2 known for any g?

## Queries

- Automated search, 29 and 30 December 2026, with "generalized additive bases" "finite abelian groups"; minimum additive basis Cartesian power finite abelian group; restricted additive basis elementary abelian group asymptotic; g-additive basis nu_g(G^n) limit; thin additive bases of order h in F_p^n; thin additive bases elementary abelian: arXiv, OpenAlex and works citing arXiv:2509.24034 and later works of its first author (answered through the Crossref fallback), TheoremSearch, zbMATH Open, Zenodo, DataCite (figshare, ResearchGate and other repositories), the Palomar and Hexagon registries, GitHub trackers of AI-produced mathematics (open-math-agents, solved-conjectures and others), and GitHub repositories, code and pull requests. 418 rows on 29 December and 690 rows on 30 December, almost all unrelated; no failed channel. The automated arXiv channel returned recent listings unrelated to the query, so arXiv was searched again by hand (next item).
- arXiv API, newest first, 30 December 2026: `abs:"additive basis" AND abs:abelian`; `abs:"additive bases" AND abs:group`; `abs:"g-additive"`; `abs:"restricted order" AND abs:basis`.
- Zenodo API, newest first, 30 December 2026: `"additive basis"`; `"additive bases"`; `Li Yip additive bases`; `"g-additive"`.
- GitHub search (code, issues, pull requests, repositories), 30 December 2026: `2509.24034`; `"Li and Yip" additive`; `"g-additive basis"`; `additive basis "Cartesian power"`; `"restricted additive basis" abelian`.

## Relevant works and verdicts

- S. Li and C. H. Yip, arXiv:2509.24034v2 (22 December 2026): poses the question; proves the double limit as g → ∞ (Theorem 1.6), the difference-basis limit for a class of groups (Theorem 1.8), and explicit bounds on ν_g(Z_{p^s}^{2n}) (Lemma A.1). No fixed-g limit for additive bases.
- Z. Jian, GitHub Jz-zzz123/Green-open-problem-40 (13 December 2026): binary linear coverings of density 1 + o(1) at every radius and in every redundancy; gives Theorem 1(a), and with elementary arguments Theorem 2, for every elementary abelian 2-group G = F_2^r. The method we adapt.
- Norm90732, GitHub lefttosolve2/open-math-agents, proofs/Green40.green_40.lean and proofs/Green40.green_40.f_eq_one_for_all.lean (December 2026): Lean 4 formalisation of a version of the binary argument. Its Vandermonde step `Green40Research.lifted_cover` (line 67) is stated over any commutative monoid and any field; the covering-density theorems are for binary codes.
- A. A. Davydov, S. Marcugini, F. Pambianco and S. Wu, arXiv:2609.16078v1, Section 3: Basic Construction QM, the classical form of the Vandermonde step (cited by Jian). Binary covering codes of radius 2.
- J. Kohlmeyer and L. Kruer (preprint, 15 September 2026) and JenW1N (Lean proof on Conjectures.io, September 2026), known to us only as cited in Jian's manuscript, Section 1: binary linear coverings of density 1 at radius two, i.e. sum bases of F_2^m. Not located.
- tomato414941, GitHub tomato414941/truth-mines, TruthMines/Results/PrescribedBases (December 2026): restricted bases of order h of size (1+o(1))(h! N)^{1/h} in every large cyclic group Z/NZ. One cyclic group, not powers of a fixed group.
- GitHub user WuJinjun-cmd, repository WuJinjun-cmd.github.io, page _pages/research-additive-bases-zh.md: a reading review of arXiv:2509.24034 in Chinese. No new result.
- W. Gao and H. Zhang, arXiv:2610.37136v1; Gao, Li, Qu, doi:10.5281/zenodo.10963976; Gao, Li, Qu, Wang, arXiv:2112.02564v1; Qu, Li, Wang, doi:10.1007/s00373-025-02895-9; Lê and Qiu, doi:10.2140/involve.2025.18.737: "additive basis" in the sense of sequences whose subsequence sums cover the group (the invariant c_0(G)) or of the order of a basis. A different notion.
- B. Bukh, P. van Hintum and P. Keevash, arXiv:2409.07442v1: bases of a given set inside a larger domain. A different question.
- Zenodo records doi:10.5281/zenodo.25638511, .25606453, .25638513, .25541725, .25606644 (December 2026, abstracts read): bases for prescribed subsets, digit constructions, integer bases. None treats G^n with fixed G.
- L. Haddad and C. Helou, doi:10.5281/zenodo.10091470 (2008), and doi:10.5281/zenodo.8288740 (2007), titles and abstracts: representation functions and random thresholds in Z_n. Not this question.

Apart from elementary abelian 2-groups (where Jian's result gives the unrestricted asymptotic and the limits for g = 1 and g = 2^t, but not the restricted case h ≥ 3 or the identity ν_{2^t−1} = ν_{2^t}), no earlier proof of these asymptotics and no fixed-g limit for g-additive bases was found. Absence of a match is provisional.
