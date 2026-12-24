# Search for earlier work: forbidden odd subset sums between N and 2N (versions 1–3)

Searches made on 19, 20 and 23 December 2026 for the three versions of this record. Each automated search ran a script that queries arXiv, OpenAlex (with Semantic Scholar and Crossref as fallbacks), TheoremSearch, zbMATH Open, Zenodo (REST and DataCite), and GitHub (repositories, forks, code, and the pull requests and issues of google-deepmind/formal-conjectures). The relevant hits were then read by hand. The raw output of the first two searches is in the archives of versions 1 and 2; this file summarises all three.

The object, in words: the largest A ⊆ {1, …, N} such that a given odd t, with N < t < 2N, is not a sum of distinct elements of A; equivalently f_c(n) = F(⌊cn⌋, n) for odd n and 1/2 < c < 1 (Erdős Problem #361, Conjecture 9.4 of arXiv:2611.17205v1).

## 19 December 2026 (version 1)

Queries: "Erdos problem 361"; "largest subset of 1..N with no subset sum equal to t"; "set of integers avoiding a subset sum odd target"; "subset sums avoiding n Matijasevick conjecture"; "maximum size set no subset summing to n, cn". Source papers: arXiv:2611.17205, arXiv:2612.28414 (works citing them, and their first authors' later works). Lean name: Erdos361.

Failed channels: zbMATH Open (certificate error in the script) was searched by hand through its API with `ti:"forbidden sum"`, `ab:"subset sum" & ab:"Erdős" & ab:"Graham"`, `ti:"subset sums" & py:2020-2026`, `ab:"no subset" & ab:"sums to"`. Hits there: Haviv 2019 (sum-free sets with a forbidden sum, a different problem), Matijasevick 2026, Conlon–Fox–Pham (t ≥ CN log N), Chen arXiv:2609.00044 (sets with few subset sums).

Read:
- Matijasevick, arXiv:2611.17205v1 (source): Theorem 1.1 (t ≤ N), Theorem 1.4(i) (f_c(n)/n → c/2 along odd n), Section 7 (computed values), Section 9, Conjecture 9.4. No exact result for N < t < 2N.
- Zhuang, Li, Cai, Yang, arXiv:2612.28414v1 (source): first-order asymptotics only.
- C. Davis, github.com/1337isnot1337/solved-conjectures, results/erdos-361 at commit d169ea9 (12 December 2026): a written proof, without independent review, of F(N, t) = ⌊N/2⌋ for odd t in [(1 + η)N, N(log N)²] and N sufficiently large, hence Conjecture 9.4 for every fixed 0 < c ≤ 1 and all sufficiently large odd n. No explicit threshold.
- Plasma AI, github.com/plasma-ai/erdos-361 at commit 06781f7 (19 December 2026): a Lean proof of an exact formula for f_c(n) for every fixed c > 0 and all sufficiently large n; no numerical threshold for 0 < c < 1.
- Foundation-0/math0 (erdos-361 study) and trentmeta/erdos-361-half-cutoff: other cutoffs (c = 1/2, even targets).
- erdosproblems.com/361 and the formal-conjectures pull requests and issues for Problem 361: no exact odd-target statement.
- Zenodo records of Henriksson ("361"), Zhuang et al. and Song et al.: recurrences, asymptotics, the range of the inverse theorem.

Verdict: no earlier statement of F(N, t) = ⌊N/2⌋ for every N and every odd t in [N + 6, 3N/2], and no explicit threshold in Conjecture 9.4, was found.

## 20 December 2026 (version 2)

Queries: as above, plus the object in words. Failed channels searched by hand: zbMATH Open (API, five queries; no statement of F(N, t) for N < t < 2N), OpenAlex citing works (through another OpenAlex client: arXiv:2611.17205 is cited by the Zenodo records of Henriksson and of Song et al.; arXiv:2612.28414 had no citing works), Zenodo with the long query (the other four queries ran).

Read: the erdosproblems.com forum thread for #361 and its proof-claims page (four comments from October 2025: constructions, the case c ≥ 1, and the bound f_c(n) ≤ cn/2 + 2 for 1/2 < c < 1 asserted with a one-line sketch; one proof claim, by Principia Math, of the non-convergence of f_c(n)/n, which for odd n uses only the lower bound from the even numbers). Davis's results/erdos-361 and the Plasma AI repository had no new commits.

Verdict: no earlier statement of F(N, t) = N/2 for every even N ≥ 10 and every odd t with N < t < 2N, and no explicit threshold for Conjecture 9.4 on the odd n with ⌊cn⌋ even, was found.

## 23 December 2026 (version 3)

Queries: "Erdos problem 361"; "largest subset of {1,...,N} with no subset summing to odd t"; "subset sum avoiding a target between 3N/2 and 2N"; "Matijasevick conjecture 9.4 subset sums"; "sets of integers avoiding a given subset sum maximal size explicit threshold". Source papers: arXiv:2611.17205, arXiv:2612.28414. Lean names: Erdos361, erdos_361, and the declarations of FormalConjectures/ErdosProblems/361.lean. All channels of the script answered (0 errors).

Searched by hand in addition:
- arXiv API: arXiv:2611.17205 and arXiv:2612.28414 are still at version 1; an arXiv search for subset sums and Erdős 361 returns only arXiv:2612.28414.
- The Hexagon preprint server (hexagonmath.org), through its works API, all 8,476 records: titles and abstracts matched for subset sums, forbidden sums, Erdős 361, Erdős–Graham and Matijasevick. The matches concern other questions (subset-sum algorithms, separated subset sums, Hilbert cubes, additive bases, zero-sum-free sets, bounded deletions); none concerns sets avoiding a prescribed subset sum in the range N < t < 2N.
- erdosproblems.com/361 (last edited 21 December 2026; the edits since 18 December correct an example in the description of arXiv:2612.28414), its forum thread and proof-claims page: unchanged since 20 December (four comments, one proof claim).
- google-deepmind/formal-conjectures: the last change to ErdosProblems/361.lean is from 13 December 2026 (a test change); no open pull request or issue about the odd-target question.
- C. Davis, results/erdos-361: two new commits on 20 December 2026. Commit 7d1cfb9 adds a Lean formalisation (results/erdos-361/FORMALIZATION.md, lean/Conjectures/Erdos361OddTarget.lean) of Conjecture 9.4 for every 0 < c < 1 and all sufficiently large odd t. Its theorems assume the sparse case of Freiman's 3k − 3 lemma as an explicit hypothesis, which is not proved; the page states that no numerical threshold is evaluated. Commit f38d0b8 corrects references and scope. Read at f38d0b8 (page, and the statement of the main theorem in the source).
- Plasma AI, plasma-ai/erdos-361: latest commit df9e8f8 (20 December 2026). Since 06781f7 only the README, the paper source and the proof guide changed; the table of counts is unchanged. The README states that for 0 < c < 1 the proof gives no numerical threshold.
- Repositories found by the script and read (README): dyzz/erdos-361 and daizisheng/erdos-361 (Lean formalisations of the asymptotic formula of arXiv:2612.28414), matejasevick/erdos361 (the Lean formalisation of arXiv:2611.17205), trentmeta/erdos-361-half-cutoff (even targets at cutoff m and target 2m), daedalus/alphaproof-nexus (an empty problem template), wispiANt/lean-proofs/forbidden-subset-sums (a limit at c = 2/3 for n ≡ 6 mod 12), the Omega Institute note on arXiv:2611.17205 (the inverse range). None states an exact value of F(N, t) for odd t between 3N/2 and 2N, or an explicit threshold.
- OpenAlex: the only work citing arXiv:2611.17205 found by the script is version 2 of this record; the works listed as citing arXiv:2612.28414 are unrelated (abelian groups, other sums). The first authors' later works found are by other people with similar names.

Verdict: no earlier statement of Theorem 8 (F(N, t) = (N − 1)/2 for odd N ≥ 15 and odd t with (3N + 1)/2 ≤ t ≤ 2N − 1), of Corollary 9, or of an explicit threshold for Conjecture 9.4 for 1/2 < c ≤ 2/3 was found. The eventual statement of Conjecture 9.4 for each fixed c and all sufficiently large odd n is claimed without refereeing and without a threshold by Davis (a written proof, and a Lean formalisation conditional on an unproved hypothesis) and by Plasma AI (Lean); the paper cites them. This is not a claim of priority.
