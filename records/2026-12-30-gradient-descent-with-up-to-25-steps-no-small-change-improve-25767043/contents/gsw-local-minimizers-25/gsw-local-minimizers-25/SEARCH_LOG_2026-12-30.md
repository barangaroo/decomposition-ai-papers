# Search for earlier work, 30 December 2026

Question searched: are the best Grimmer–Shu–Wang schedules (arXiv:2410.16249, OBS-G) local or global minimizers, over all fixed step sizes, of the worst case of ‖∇f(x_N)‖² given f(x_0) − min f, for gradient descent on smooth convex functions?

## Queries

- Automated search with "locally optimal step sizes gradient norm smooth convex", "spurious local minima optimal stepsizes gradient descent performance estimation", "strict local minimizer worst-case rate gradient descent stepsize schedule", "minimax optimal stepsize schedule gradient descent gradient norm basic composable": arXiv, OpenAlex and works citing arXiv:2410.16249 and arXiv:2203.07305 (answered through fallback indexes, among them Semantic Scholar and Crossref), TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub. 733 rows in four runs, almost all unrelated, no failed channel.
- arXiv API, newest first: `abs:"gradient descent" AND abs:stepsize AND abs:"local minimizer"`; `abs:"stepsize schedule" AND abs:"gradient descent" AND abs:optimal`; `abs:"performance estimation" AND abs:"locally optimal"`; `abs:"silver stepsize"`; `all:"final gradient norm" AND all:"gradient descent"`. Newest entry 26 December 2026.
- Zenodo API, newest first: `"stepsize" AND "gradient descent"`; `"step sizes" AND "gradient descent" AND "worst case"`; `Grimmer Shu Wang schedule`; `"final gradient norm" AND "gradient descent"`.
- GitHub repositories: "gradient descent stepsize schedule". Three web searches.

## Relevant works and verdicts

- The author's record doi:10.5281/zenodo.25759359 — all global minimizers for this criterion, N ≤ 5. It implies the present theorem for N ≤ 5. Nothing for N ≥ 6.
- The author's record doi:10.5281/zenodo.24586801 — strict local minimizers for the objective gap, N = 3, 4, 5, with explicit neighbourhoods. Different criterion.
- The author's records doi:10.5281/zenodo.25593072 and doi:10.5281/zenodo.25751327 — global minimizers for the objective gap, four nonnegative steps, and four and five real steps. Different criterion; no theorem is known to us that transfers optimality between the two criteria for all schedules.
- Grimmer, Shu, Wang, arXiv:2410.16249v2: construction, worst-case values, conjecture; no optimality statement among all schedules. Its footnote 1 and its remark on the final gradient (Section 2) report proofs of conjectures on constant step sizes, not of Conjectures 1 and 2.
- Zhang, Jiang, arXiv:2410.12395v2: constructions and worst-case values. Section 6.1 and Table 2 compare them with the numerical schedules of Das Gupta, Van Parys and Ryu, note that those may not be optimal, and conjecture that their own schedules are globally optimal for the objective gap. No optimality proof.
- Agrawal, doi:10.5281/zenodo.25598403 — global optimality for at most two nonnegative steps.
- Das Gupta, Van Parys, Ryu, arXiv:2203.07305v5: numerical global optimization for the objective gap up to 25 steps and numerical local optimization up to 50 steps. No proof of local optimality, other criterion.
- Liu, Chen, Jiang, Wang, arXiv:2609.11788v2 (abstract and introduction read): which split is best inside the recursive families; not a comparison with other schedules.
- Chikhi, arXiv:2609.13765v2 (abstract read): constant and silver schedules, last iterate.
- Lower bounds on rates and other settings, judged by title and abstract: arXiv:2609.09152v3, arXiv:2609.26873v2, arXiv:2611.30100v2, arXiv:2608.10418v1, arXiv:2607.02053v1, arXiv:2612.42935v1 (randomized), arXiv:2612.38130v1 (adaptive), arXiv:2611.05242v1 (strongly convex), arXiv:2612.21818 (extrapolation).

## Not read

- S. Thirumal, "The worst-case final gradient norm of fixed-step gradient descent" (2026): Semantic Scholar lists it as citing one of the two source papers. We found no text or abstract. Its title suggests worst-case values for given steps.

No proof for six or more steps was found. Absence of a match is provisional.
