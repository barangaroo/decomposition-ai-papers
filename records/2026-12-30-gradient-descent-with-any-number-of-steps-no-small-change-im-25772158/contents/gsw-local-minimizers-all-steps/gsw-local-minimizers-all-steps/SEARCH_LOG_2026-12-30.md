# Search for earlier work, 30 December 2026

Question searched: for every number of steps N, is a best basic Grimmer–Shu–Wang schedule (arXiv:2410.16249, OBS-G) a local minimizer, over all fixed step sizes, of the worst case of ‖∇f(x_N)‖² given f(x_0) − min f, for gradient descent on smooth convex functions?

## Queries

- All 48 works that Semantic Scholar lists as citing arXiv:2410.16249 (list loaded on 30 December 2026): titles read; the abstracts of the 33 with an arXiv number fetched and searched for local or strict optimality, perturbation and uniqueness statements. OpenCitations has no entry for the paper.
- arXiv API, newest first: `all:"gradient descent" AND all:"local minimizer" AND all:stepsize`; `all:"stepsize schedule" AND all:"locally optimal"`; `all:"stepsize schedules" AND all:"minimax optimal"`; `abs:"silver stepsize"`. Newest entry 26 December 2026.
- Zenodo API, newest first: `"gradient descent" AND stepsize`; `"silver stepsize"`; `"Grimmer" AND "stepsize"`; `"gradient descent" AND "local minimizer"`; `"step sizes" AND "gradient descent" AND "smooth convex"`. Newest entry 29 December 2026.
- GitHub repositories: "gradient descent stepsize schedule", by last update. Web searches.
- The searches of the same day for the case N ≤ 25 (log in doi:10.5281/zenodo.25767043): arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub.
- OpenAlex was not available for the new queries (daily limit reached).

## Relevant works and verdicts

- The author's record doi:10.5281/zenodo.25767043 — all best basic schedules with N ≤ 25 are strict local minimizers. It implies the present theorem for N ≤ 25. Its criterion holds for every N and is used here.
- The author's record doi:10.5281/zenodo.25759359 — all global minimizers for N ≤ 5.
- The author's record doi:10.5281/zenodo.24586801 — strict local minimizers for the objective gap, N = 3, 4, 5. Different criterion.
- Liu, Chen, Jiang, Wang, arXiv:2609.11788v2 — which split is best inside the recursive families, with all ties, and the growth of the best rates. Section 3 of the paper overlaps with it and credits it. No comparison with schedules outside the families.
- Grimmer, Shu, Wang, arXiv:2410.16249v2, and Zhang, Jiang, arXiv:2410.12395v2 — constructions, worst-case values, conjectures. No optimality statement among all schedules.
- arXiv:2610.42048v1, arXiv:2611.32428v1 (stochastic gradient descent), arXiv:2609.13765v2 (constant and silver schedules) and the work on the last iterate and relaxed proximal point via s-composability (constant step sizes), judged by abstract: optimal step sizes in other settings.
- Grimmer, Jo, Park, arXiv:2609.07671v1, abstract and Theorem 1.2 read: the unique optimal methods for this criterion and two others among all fixed-step first-order methods, whose steps may use all earlier gradients. Gradient descent is a smaller class, so this does not decide the present question.
- S. Agrawal, doi:10.5281/zenodo.25598403, Theorem 4(i): the constructed schedule is the only global minimizer for N ≤ 2 and nonnegative steps. Contained in the N ≤ 5 record except for the method of proof.
- Lower bounds on rates, judged by title and abstract: arXiv:2609.09152v3, arXiv:2609.26873v2, arXiv:2611.30100v2. They concern the order of the rate, not single schedules.
- arXiv:2612.42935v1 (randomized), arXiv:2612.38130v1 (adaptive), judged by abstract: other settings.

## Not read

- S. Thirumal, "The worst-case final gradient norm of fixed-step gradient descent" (2026), and two more titles without arXiv number, "The Information Cost of Order in Gradient Descent" and "Entropy Rigidity at the Silver Rate": listed by Semantic Scholar as citing the source paper; we had no text. The titles suggest worst-case values and rates.

No proof for 26 or more steps was found. Absence of a match is provisional.
