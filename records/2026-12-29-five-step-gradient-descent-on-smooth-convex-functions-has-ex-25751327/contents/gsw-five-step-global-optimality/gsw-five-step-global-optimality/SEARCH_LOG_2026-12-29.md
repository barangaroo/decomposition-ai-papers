# Search for earlier work, 29 December 2026

Question searched: is the minimum over all five-step schedules of the worst-case objective gap of gradient descent on smooth convex functions known, and is it known to be attained only at the Grimmer–Shu–Wang schedule (arXiv:2410.16249, Conjecture 1 for n = 5)?

## Queries

- Automated search with "Grimmer Shu Wang minimax optimal stepsize conjecture OBS-F" and "exact worst-case optimal fixed step sizes gradient descent five steps smooth convex performance estimation": arXiv, OpenAlex (answered through the Semantic Scholar and Crossref fallbacks), TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub; works citing arXiv:2410.16249 and later works of its first author. 209 rows, almost all unrelated.
- arXiv API, newest first: `abs:stepsize AND abs:"gradient descent" AND abs:optimal`; `all:Grimmer AND all:composable`; `abs:"stepsize schedule"`; `abs:"stepsize schedules"`; `abs:"step sizes" AND abs:"minimax optimal"`; `abs:"performance estimation" AND abs:stepsize`; `au:"Benjamin Grimmer"`. Up to 20 rows each, newest entry 28 December 2026.
- Zenodo API, newest first: `title:(stepsize AND gradient)`; `title:(stepsizes)`; `title:("step sizes" AND gradient)`; `"Grimmer" AND "stepsize"`; `"five-step" AND "gradient descent"`; `"minimax optimal" AND "stepsize schedule"`; `"performance estimation" AND "stepsize"`.
- GitHub repositories, issues and pull requests: "Grimmer stepsize conjecture", "minimax optimal stepsize gradient descent". No hits.

## Relevant works and verdicts

- Das Gupta, Van Parys, Ryu, arXiv:2203.07305v5 (Math. Program. 204, 2024; Section 6.1 and Tables 11, 12 read): numerically optimal schedules for up to 25 steps. For five steps the table gives (1.414214, 2.0, 1.414214, 3.557647, 1.5) with worst case 0.024071, reported as certified globally optimal by a customized numerical branch-and-bound solver (Gurobi). These are the decimals of the schedule of Theorem 1. No exact proof and no uniqueness statement; closest earlier result.
- Grimmer, Shu, Wang, arXiv:2410.16249v2: source of the exact construction, of the proof of its worst case, and of the conjecture; the conjecture is stated, not proved.
- Grimmer, Shu, Wang, arXiv:2612.42935v1 (26 December 2026, abstract read): randomized schedules beat fixed schedules in order. Not about the best fixed schedule for five steps.
- The author's records doi:10.5281/zenodo.24586801 (strict local optimality for three, four and five steps) and doi:10.5281/zenodo.25593072 (four steps, nonnegative schedules).
- Jeong, Hong, arXiv:2611.30100v2: lower bound of the silver order; no exact constant for a fixed number of steps.
- arXiv:2609.09152v3 and arXiv:2608.10418v1 (lower bounds on the exponent), arXiv:2609.11788v2 (recursive compositions), arXiv:2609.13765v2 and arXiv:2609.11784v1 (s-composability of constant steps), arXiv:2609.07671v1 (fixed-step first-order methods), arXiv:2605.11421v2 (constant steps), arXiv:2610.42048v1 (stochastic), arXiv:2612.38130v1 (adaptive steps): judged by title and abstract or by the earlier log of the four-step record; different questions.
- Zenodo 25459838 (introduction and Proposition 4 read): the best two-step schedule in [0,2]², with proof. The analogous question for two steps on a restricted square; it does not treat five steps.
- Zenodo 25694629 (randomized steps), 25747646 (randomized steps), 25598403 (strongly convex), 25592245 (arcsine schedule): judged by title or description; different questions.

No proof for five steps was found. Absence of a match is provisional.
