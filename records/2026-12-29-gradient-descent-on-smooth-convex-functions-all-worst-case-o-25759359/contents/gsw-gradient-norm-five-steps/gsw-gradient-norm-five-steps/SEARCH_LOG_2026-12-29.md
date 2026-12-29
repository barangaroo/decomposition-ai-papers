# Search for earlier work, 29 December 2026

Question searched: which fixed step sizes h in ℝ^N minimize the worst case of ‖∇f(x_N)‖² given f(x_0) − min f, for gradient descent on smooth convex functions, N ≤ 5 (Grimmer–Shu–Wang, arXiv:2410.16249, Conjecture 2)? Is there a proof of optimality or uniqueness?

## Queries

- Automated search with "minimax optimal stepsize gradient descent final gradient norm", "g-composable stepsize schedule", "optimal fixed step sizes gradient descent gradient norm smooth convex function value gap", and the decimals "0.0623396" and "0.0481414": arXiv, OpenAlex (answered through fallback indexes), TheoremSearch, zbMATH Open, Zenodo, DataCite, GitHub; works citing arXiv:2410.16249 and later works of its first author. 488 rows, almost all unrelated, no failed channel.
- arXiv API, newest first: `all:"gradient descent" AND all:stepsize AND all:"gradient norm"`; `all:"gradient descent" AND all:"minimax optimal" AND all:stepsize`; `all:"performance estimation"`; `au:"Grimmer" AND cat:math.OC`; `all:stepsize AND all:"gradient descent" AND all:composable`; `all:"silver stepsize"`; `abs:"optimal" AND abs:"stepsize schedule" AND abs:"smooth convex"`. Up to 25 rows each, newest entry 26 December 2026.
- Zenodo API, newest first: `"gradient descent" AND stepsize`; `Grimmer AND Shu AND Wang`; `"gradient norm" AND "step sizes"`.
- GitHub repositories, issues and pull requests: "g-composable stepsize", "gradient norm stepsize schedule optimal proof", "2410.16249", "2410.12395".

## Relevant works and verdicts

- Grimmer, Shu, Wang, arXiv:2403.14045v4 (Sections 1 and 2 read; INFORMS Journal on Optimization 7(2), 2025): schedules for the final gradient for N = 2^k − 1 with proved worst-case values, among them the schedules of Theorem 1 for one and three steps. No optimality proof.
- Master's theses at UCLouvain by A. Daccache (2019) and D. Eloi (2022), named in that paper (abstracts read, full texts searched): conjectured worst cases for two and three steps, for the objective accuracy. The final gradient is not treated.
- Zenodo 25459838 (abstract read): exact worst case of two steps for the objective gap. Different criterion.
- Zhang, Jiang, arXiv:2410.12395v2 (Section 5 and Tables 1 and 2 read; first version 16 October 2024; published in SIAM Journal on Optimization 36(2), 2026): constructed schedules for the final gradient and proved their worst-case values. Reversals of their table entries for four and five steps are schedules of Theorem 1. No optimality proof over all schedules.
- Grimmer, Shu, Wang, arXiv:2410.16249v2: construction, worst-case values, and the conjecture; the conjecture is stated, not proved.
- Agrawal, doi:10.5281/zenodo.25598403 (Theorem 4 read): for at most two nonnegative steps the constructed schedule is the only optimal one, also for the final gradient and without strong convexity. Closest earlier result; it does not treat three or more steps.
- Grimmer, Jo, Park, arXiv:2609.07671v1 (introduction read): the method OGM-G is the unique optimal fixed-step first-order method for this criterion. The class is larger (methods may combine all earlier gradients), so it does not decide the best step sizes of gradient descent.
- The author's records doi:10.5281/zenodo.25593072 and doi:10.5281/zenodo.25751327: the objective gap, four and five steps.
- Shu, Wang, arXiv:2609.03281v1 (abstract read): explanations of the exchange of worst cases under reversal; no theorem for all schedules.
- arXiv:2609.13765v2 and Zenodo 25430945 (one constant step, final gradient given the initial distance), arXiv:2609.11784v1 (s-composability of constant steps), arXiv:2609.11788v2 (recursive compositions), arXiv:2611.05242v1 (strongly convex constructions), arXiv:2607.02053v1, arXiv:2608.10418v1, arXiv:2609.09152v3 and arXiv:2611.30100v2 (lower bounds on rates), arXiv:2612.42935v1 (randomized), arXiv:2612.38130v1 (adaptive), arXiv:2610.42048v1 and arXiv:2611.32428v1 (stochastic): judged by title and abstract; different questions.
- GitHub: items on arXiv:2410.16249 in one repository formalize elementary properties of the rates (Lemma 4 of that paper), not the conjecture.

No proof for three, four or five steps was found. Absence of a match is provisional.
