# Prior-work search, 23 December 2026

Question searched: the maximal ordinary rank of complex 4 × 4 × 4 tensors (equivalently, the least r such that every tensor in ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴ is a sum of r simple tensors), and any proof that it equals eight.

Verdict: **the value eight is already proved.** K. Josefsson's GitHub repository `kejace/maxrank-444` contains a manuscript dated 13 December 2026 and a Lean 4 formalization of the complex statement, both present in the first commit (`1c26e55`, 13 December 2026, 10:33 UTC). Atkinson and Lloyd (1980, p. 21) reported 8 ≤ r(4,4,4) ≤ 9 from unpublished work of Lloyd. Open Math Results posted a proof of 8 ≤ r(4,4,4) ≤ 9 on 7 December 2026. The accompanying paper is therefore a second proof and claims no priority. No other determination of the value was found.

## Queries

- "maximal rank 4x4x4 tensor"
- "maximal rank of a 4 by 4 by 4 complex tensor is eight"
- "maximum tensor rank complex 4 x 4 x 4"
- "maximal rank three-way tensors"
- "bounds on the ranks of some 3-tensors"
- Works citing, and later works by the first author of: Atkinson–Lloyd (doi:10.1016/0024-3795(80)90202-5), Sumi–Miyazaki–Sakata (arXiv:0806.4048), Buczyński–Michałek (arXiv:2611.34052), Bruzda–Friedland–Życzkowski (arXiv:1912.06854).
- Lean names `isMaxRank_cube` and `0805.3777` in google-deepmind/formal-conjectures (pull requests and issues, open and closed) and in GitHub code.

## Channels

| Channel | Result |
|:--|:--|
| arXiv API | Failed for every query (HTTP 429). Replaced by a hand search of the arXiv listing (abstracts containing "maximal rank" and "tensor", newest first): no paper determines the 4 × 4 × 4 complex maximum. |
| OpenAlex | Served through the Crossref and Semantic Scholar fallbacks; searched. |
| TheoremSearch | Searched. |
| zbMATH Open | Failed for four of five queries (HTTP 502); the fifth returned no hits. Not replaced. |
| Zenodo | Searched; no relevant record. |
| GitHub repositories, forks and code | Searched, plus hand searches of repositories and code. |
| formal-conjectures pull requests and issues | Searched. |
| Local index of public Lean repositories (including google-deepmind/formal-conjectures at commit `3bc39c3`) | Searched. |
| Web | Hand searches. |

## Relevant hits and verdicts

- **K. Josefsson, `kejace/maxrank-444`** (GitHub). Repository created 13 December 2026, 10:33 UTC; first commit `1c26e55` contains the manuscript "The maximal rank of a 4 × 4 × 4 tensor is eight" (dated 13 December 2026; Theorem 1.1: MaxR = 8 over every algebraically closed field of characteristic zero) and a Lean 4.36 formalization of `ExactMaxRank ℂ 4 4 4 8`. Read at revision `643804e` (14 December 2026). An archive copy, `PalomarArchive/kejace--maxrank-444--b7f098996c99`, was created on 18 December 2026. **Prior proof of the value; credited as the first proof.**
- **M. D. Atkinson and S. Lloyd, Linear Algebra Appl. 31 (1980) 19–31.** Page 21, between Theorems 1 and 2: "it is known (Lloyd, unpublished) that 8 ≤ r(4,4,4) ≤ 9", with r defined over ℂ. Theorem 2: rank at most ⌈p/2⌉n for an n × n × p tensor whose slice determinant is nonzero with no repeated factor. Read in the authors' copy (retrieved through a web archive on 23 December 2026, since the host refused the connection). **Earlier interval and the criterion used; credited.**
- **Open Math Results, `kolinhuang0427/open-math-results`, revision `d579497` (7 December 2026).** Proves 8 ≤ MaxR_ℂ(4,4,4) ≤ 9 with the exterior-algebra example over every field, and leaves 8 versus 9 open. **Earlier proof of the interval; credited.**
- **google-deepmind/formal-conjectures** at commit `3bc39c3`: `isMaxRank_cube` is still marked open; `isMaxRank_cube_bounds` records ⌈n³/(3n−2)⌉ ≤ R ≤ n(n+1)/2, that is 7 ≤ R ≤ 10 for n = 4. No pull request or issue about the 4 × 4 × 4 value was found. **Not prior work on the value.**
- **Bruzda, Friedland and Życzkowski, arXiv:1912.06854v4**, Section 4.6, display (4.25): r_max(4,4,4) ≤ 10, r_gen(4,4,4) = 7. **Background.**
- **Buczyński and Michałek, arXiv:2611.34052v1 (25 November 2026).** Maximal rank of n × n × n tensors is n²/3 + O(n^{3/2}); for n = 4 it cites the uniform bound n(n+1)/2 = 10. **Background; no value at n = 4.**
- **Sumi, Miyazaki and Sakata, arXiv:0806.4048v2**, Proposition 4.9(2): max.rank_ℂ(4,4,3) ≤ 7. **Used.**
- **J. Yang, arXiv:2609.05648v1.** The maximum over 𝔽₂ in this format is 9 (Table 3). **Different field.**
- Works citing Atkinson–Lloyd found through the fallbacks include papers on quaternion tensors, typical ranks, symmetric ranks and strongly orthogonal ranks. **None concerns the complex 4 × 4 × 4 maximum.**
- J. Buczyński and J. M. Landsberg, *Ranks of tensors and a generalization of secant varieties* (Linear Algebra Appl. 438 (2013)): checked by title and by its use in Buczyński–Michałek; full text not read. J. M. F. ten Berge's papers on typical and maximal ranks concern 2 × n × n and other small formats. G. M. Bergman's work on change of base field was not searched separately. **No 4 × 4 × 4 determination found.**

## Limits

arXiv (automated) and zbMATH Open failed and were replaced only in part by hand searches. The search cannot exclude unindexed private work.
