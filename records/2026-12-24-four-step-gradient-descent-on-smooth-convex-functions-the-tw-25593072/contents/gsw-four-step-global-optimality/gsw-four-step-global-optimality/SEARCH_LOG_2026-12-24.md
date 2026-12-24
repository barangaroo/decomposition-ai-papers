# Search for earlier work, 24 December 2026

Question searched: is the minimum over nonnegative four-step schedules of the worst-case objective gap of gradient descent on smooth convex functions (performance-estimation setting) known, and is it known to be attained only at the two Grimmer–Shu–Wang schedules (arXiv:2410.16249, Conjecture 1)? Also: is it known that one-dimensional functions give a strictly smaller four-step minimax value?

## Queries

1. minimax optimal stepsize schedule gradient descent four steps
2. Grimmer Shu Wang conjecture optimized basic composable stepsize
3. globally optimal fixed step sizes gradient descent performance estimation N=4
4. optimal stepsize schedule gradient descent smooth convex minimax global

Source papers whose citing works and later works of the first author were requested: arXiv:2410.16249 (Grimmer, Shu, Wang), arXiv:1502.05666 (Taylor, Hendrickx, Glineur).

## Channels

| Channel | Result |
|---|---|
| arXiv API, queries 1–4 | queries 3 and 4 failed (rate limit); repeated by hand (below) |
| OpenAlex (Crossref fallback), queries | 267 rows over all channels, almost all unrelated; relevant rows below |
| OpenAlex citing works of arXiv:2410.16249 and arXiv:1502.05666 | failed: the identifiers resolved to unrelated records, and the direct OpenAlex and Semantic Scholar citation queries were refused (daily budget / rate limit); replaced by the hand searches below |
| TheoremSearch (theorem statements) | constant-stepsize and concatenated-schedule results only (e.g. arXiv:2410.12395, arXiv:2406.17506); nothing on four-step optimality |
| zbMATH Open | one 2026 preprint on proximal stochastic gradient (arXiv:2611.32428); query 2 failed (proxy error) |
| Zenodo (API, four queries) | records on two-step schedules, proximal gradient, silver schedules, the arcsine schedule and related questions (below); none on four-step optimality |
| GitHub repositories, pull requests, issues and code; google-deepmind/formal-conjectures | no hits for the conjecture, the schedules or the problem; the conjecture is not in formal-conjectures (code and issue searches empty) |

## Searches by hand (24 December 2026)

- arXiv API, abstracts, newest first: `stepsize AND minimax AND "gradient descent"`; `Grimmer AND composable`; `"optimal stepsizes" AND "gradient descent"`; `"step sizes" AND "minimax optimal"`; `"stepsize schedule" AND optimal` (106 rows in total, up to arXiv:2612.38130 of 23 December 2026).
- arXiv author listing of B. Grimmer, 2025–2026 (16 papers).
- Zenodo API by title (`title:(stepsize AND schedule)`, `title:(stepsizes)`, `title:(stepsize)`, `title:("step sizes")`) and by relevance and date for free-text queries (Grimmer and stepsize; minimax optimal stepsize schedule; four steps gradient descent; Grimmer Shu Wang conjecture; performance estimation schedule). Several requests were rate-limited and repeated until they answered. The only records matching both Grimmer and stepsize are the author's earlier record and doi:10.5281/zenodo.25430945 (a final-gradient conjecture); the title searches return the records listed below and unrelated signal-processing and numerical-integration records.
- The Hexagon repository (hexagonmath.org), searches `stepsize`, `step size`, `Grimmer`, `gradient descent`, `performance estimation`, `minimax`; the 16 relevant-looking records were opened.
- General web search for a proof of global minimax optimality of four-step schedules.

## Relevant works found and verdicts

- Grimmer, Shu, Wang, arXiv:2410.16249v2: composable schedules, the OBS-F construction, Conjecture 1 (every minimax optimal schedule is basic and f-composable). Source of the question; the conjecture is stated, not proved.
- Das Gupta, Van Parys, Ryu, Mathematical Programming 204 (2024), doi:10.1007/s10107-023-01973-1: numerically globally optimal schedules for N ≤ 25 by branch and bound; floating point, no proof.
- The author's earlier record, doi:10.5281/zenodo.24586801: exact rates at the two schedules, strict local optimality on balls of radius 1/512, and a cover leaving a region of volume 1115/2048; global optimality stated as open. Extended here.
- Jeong, Hong, arXiv:2611.30100v2: lower bound c·n^(−log₂(1+√2)) for every schedule (order only, unspecified constant). No exact constant for fixed n.
- Liu, Chen, Jiang, Wang, arXiv:2609.11788v2: optimal splits within recursive constructions (a conjecture of Zhang and Jiang); not optimality over all schedules.
- Zhao, arXiv:2609.11784v1, and Chikhi, arXiv:2609.13765v2: s-composability of the constant schedule; not variable schedules.
- Jo, Park, Grimmer, arXiv:2609.07671: optimality and uniqueness of OGM-type methods among fixed-step first-order methods; not plain gradient descent schedules.
- Grimmer, Shen, arXiv:2610.42048v1: optimal schedules for stochastic gradient descent with steps in [0, 1.5]^N and large noise; does not cover long steps or the noiseless case.
- Zhang, arXiv:2605.11421v2: constant-stepsize minimax bound; not variable schedules.
- Ye, Liu, arXiv:2609.09152v3: lower bound Ω(n^(−p−o(1))) for nonnegative schedules, p = log₂(1+√2); Ma, Chen, arXiv:2608.10418v1: Ω(T^(−1.9319)); Jung, Cho, Yun, arXiv:2609.04032v2: Ω(N^(−1.450)) and anytime bounds. Asymptotic exponents only; none decides N = 4. Cited in the introduction (found in the referee's search, abstracts read).
- Zenodo record doi:10.5281/zenodo.25459838 (anonymous, unrefereed, version 0.1.0-candidate, 20 December 2026; PDF read): exact worst-case objective gap of two steps for curvature ratio κ ∈ [0, 1) (proving a conjecture from the Louvain master's theses of Daccache 2019 and Eloi 2022); three-step results on boxes and a grid; its Theorem 6 states that for any N and steps in (0, 2] the worst gap is attained and some worst case has rank at most N. It does not decide N = 4, and Theorem 6 does not apply to the schedules here, which have a step ≈ 3.005 > 2. Cited in the scope section.
- Zenodo records 10.5281/zenodo.25491691, 10.5281/zenodo.24669519 (proximal gradient), 10.5281/zenodo.25592245 and 10.5281/zenodo.25266921 (arcsine schedule), 10.5281/zenodo.25402751 (nonconvex, periodic stepsizes), 10.5281/zenodo.25430945 (final-gradient conjecture): different questions.
- Hexagon records 2612.04030, 2612.03862, 2612.04787 (asymptotic structure of silver-rate schedules), 2612.03858 (final gradient norm, constant steps), 2612.05073 (stochastic), 2612.04157 and 2612.03438 (nonconvex): different questions.

No proof that the two schedules are the global minimizers over nonnegative four-step schedules, and no statement of the one-dimensional separation, was found. Absence of a match is provisional.
