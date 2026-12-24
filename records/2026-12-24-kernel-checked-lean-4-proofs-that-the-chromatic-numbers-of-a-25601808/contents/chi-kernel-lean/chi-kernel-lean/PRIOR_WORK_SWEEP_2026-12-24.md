# Prior-work search log, 24 December 2026

Question: is there a formal (machine-checked) proof of an upper bound on the chromatic number of the unit-distance graph of ℝ⁵, ℝ⁶ or ℝ⁷, in particular of χ(ℝ⁵) ≤ 124, χ(ℝ⁶) ≤ 320 or χ(ℝ⁷) ≤ 832, other than version 1 of this record? This record claims no new bound; the search concerns the formalization only. (Corrected after an independent review on 24 December 2026: the first version of this log missed the formal proofs listed under "Formal proofs of other bounds" below.)

## Channels and queries

Phrases, each sent to every channel below:
1. "chromatic number of R^7 at most 832"
2. "Lean formal proof chromatic number Euclidean space upper bound"
3. "unit distance graph chromatic number Lean 4 kernel decide"
4. "chromatic number seven-dimensional Euclidean space"

| Channel | Result |
|---|---|
| arXiv API | no relevant hit for phrases 1–3; phrase 4 refused (HTTP 429). By hand afterwards: abstracts with "chromatic number" AND "Lean" (newest 10), "chromatic number" AND "Euclidean space" (newest 15), "chromatic number" AND "seven-dimensional": no formal proof for a fixed dimension n ≥ 3. |
| OpenAlex (Crossref fallback) | general graph-colouring titles only; works citing Arman–Bondarenko–Prymak–Radchenko (doi:10.37236/11794): one 2025 paper on independence numbers of distance graphs, not a formalization. The later works of its first author: refused (HTTP 429). |
| zbMATH Open, TheoremSearch | no formal proof of a fixed-dimension bound. |
| Zenodo | nearest: a record claiming a formal treatment of the plane (doi:10.5281/zenodo.20149767), plane unit-distance graph records; nothing for ℝ⁵–ℝ⁷. |
| GitHub repositories, code, Lean READMEs | Lean code mentioning `unitDistanceGraph`: google-deepmind/formal-conjectures (Erdős Problem 704), lefttosolve2/open-math-agents (proof attempts of the asymptotic statements of Problem 704), LeanPool/lean-pool (plane colourings and the Moser lattice), danielvarga/udg-independence-ratio, daniel-munro/leaps-in-bounds, paulklemstine/Lean, plby/lean-proofs (Erdős 957). By hand: code search for `dim_seven_upper`, "Colorable 832", "chromaticNumber 832" returned no hits. |
| formal-conjectures pull requests and issues (`Erdos704`, `unitDistanceGraph`) | PR #8620 (open, proof of the cube-colouring variant), PR #7159 (open, three-dimensional Hadwiger–Nelson statement), PR #6813 (merged, adds Problem 704). No statement or proof for a fixed dimension 5, 6 or 7. |
| formal-conjectures main branch, `FormalConjectures/ErdosProblems/704.lean`, read by hand | nine statements, each either asymptotic in n (growth of χ(G_n), Frankl–Wilson, Raigorodskii, Davies, Larman–Rogers) or a bound uniform in n (the cube colouring, (2+√n)^n colours); none for a fixed dimension; the definition of `unitDistanceGraph` equals the copy in `lean/ChiLean/UpstreamBridge.lean`. |

## Formal proofs of other bounds (read through the GitHub API on 24 December 2026; no code run)

- daniel-munro/leaps-in-bounds, commit d2293e7 (24 Dec 2026): Lean 4 + Mathlib proofs `LeapsInBounds.Proofs.ChromaticNumberFive132.upper : ChromaticNumberSpace.UpperBound 5 132` and `LeapsInBounds.Proofs.ChromaticNumberSix.upper : ChromaticNumberSpace.UpperBound 6 343` (certificates dated 10 Dec 2026, after version 1 of this record of 5 Dec 2026), and Lean certificates for upper bounds in ℝ², ℝ³, ℝ⁴, ℝ⁸, ℝ¹⁰, ℝ¹¹, ℝ¹² (7, 15, 43, 2401, 45619, 177147, 531441). No certificate for ℝ⁷. `UpperBound n k` is the existence of a map ℝⁿ → Fin k with no monochromatic pair at distance 1, the same meaning as our `chi_R*_le_*_kernel` statements.
- google-deepmind/formal-conjectures PR #8620 (open, 28 Nov 2026): proves `erdos_704.variants.cube_colouring`, χ(ℝⁿ) ≤ (2+√n)ⁿ for every n.
- ZIB-IOL/lemmata: Lean files on unit-distance colourings of ℝ³ (`lean/Lemmata/ThreeSpaceColoring`, `ThreeSpaceNine`, `ThreeSpaceColorBounds`; its documentation states 8 ≤ χ(ℝ³) ≤ 15).

## Verdict

No earlier formal proof of the bounds 124 (ℝ⁵), 320 (ℝ⁶) or 832 (ℝ⁷) was found, and no formal upper bound for ℝ⁷ other than the general cube-colouring bound of PR #8620. Formal proofs of the weaker bounds χ(ℝ⁵) ≤ 132 and χ(ℝ⁶) ≤ 343 exist (leaps-in-bounds, 10 Dec 2026). The bounds themselves were published in doi:10.5281/zenodo.24521413, doi:10.5281/zenodo.24521608 and doi:10.5281/zenodo.24523816. Failed channels are named in the table; this is not a claim of priority.
