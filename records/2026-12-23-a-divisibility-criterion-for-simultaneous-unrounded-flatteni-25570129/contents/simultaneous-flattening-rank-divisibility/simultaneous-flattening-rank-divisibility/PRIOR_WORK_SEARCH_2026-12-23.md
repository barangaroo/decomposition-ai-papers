# Literature search log, 23 December 2026

This log repeats and extends the comparison of 16 December 2026 (`PRIOR_WORK_SWEEP_2026-12-16.md`). It makes no claim of priority.

## Queries

Searched in words, on every channel below:

1. "simultaneous flattening rank two errors divisible error"
2. "simultaneous saturation tensor cuts composite denominator"
3. "partial transpose rank cyclic band matrix digit exchange"
4. "wrap-around burst erasure code cyclic window unimodular"

Additional searches: arXiv listing queries `all:"arithmetic tensor geometry"`, `all:"divisible error" AND all:rank` and `all:"simultaneous" AND all:"flattening" AND all:rank`, sorted by submission date; web searches for "two-error tensor simultaneous cuts flattening rank divisible error" and for matrices keeping one rank under every partial transpose of a mixed-radix index; works citing, and later works by the author of, doi:10.5281/zenodo.25135691 and doi:10.5281/zenodo.25188615.

## Channels

- arXiv: the automated keyword queries returned HTTP 429 (rate limit). The listing queries above were run by hand afterwards and succeeded.
- OpenAlex (with Crossref fallback): answered; no citing works were returned for the two Zenodo records, and the later-works lookup found no author record. This channel is therefore incomplete.
- TheoremSearch (theorem statements): answered; no relevant statement.
- zbMATH Open: answered for three queries with no hits; the fourth returned HTTP 502.
- Zenodo (records API and DataCite): answered.
- GitHub repositories, forks and code: answered through the search tool; later direct GitHub API queries hit the hourly rate limit. Repository READMEs found below were read directly.
- Web: answered.

## Relevant hits and verdicts

- S. Gao, *Arithmetic Matrix Approximation and Rank-Constrained Lifts*, arXiv:2612.36054v1 (22 December 2026). Single-matrix approximation under a rank bound, a denominator and divisible corrections. It cites the two Zenodo records above and notes that the earlier record also treats several cut ranks at once; it does not itself treat simultaneous attainment. Cited in the paper as [12]. Not a prior proof.
- P. Feng, *Arithmetic Tensor Geometry and the Cost of Sharing Information*, arXiv:2612.21913v1 (14 December 2026). Section 14.3 asks for one tensor passing rank tests on every submatrix in a different memory-retrieval model, without a denominator condition. Not a prior proof.
- Z. Zhu, J. Ren and Q. Liu, *Sharp Two-Cut Trade-offs and Three-Cut Separations for Restricted Partition Rank*, arXiv:2612.31998v1 (19 December 2026). Decompositions of graph tensors across prescribed cuts; no divisible error. Not a prior proof.
- J. R. Higuchi, *Simultaneous tensor cuts and the cost of quantum verification on a line*, doi:10.5281/zenodo.25456904 (20 December 2026). Boolean completions of rank one on k cuts of a promise problem. Different problem.
- OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry* (14 December 2026) and the two OpenAI manuscripts of 19 December 2026 on elliptic curves over the rationals, read in the openai/math repository at revision 25d68c0. They do not treat the simultaneous saturation question.
- GitHub repository l9i98672/higher-cost (updated 23 December 2026): Lean formalization of parts of the single-cut bound of *Arithmetic tensor geometry*, Theorem 2.1, and literature notes. Not a prior proof.
- GitHub repository huangliangmengdie/two-error-rank-bounds (13 December 2026): individual-cut bounds, already cited as [11]. It makes no assertion of simultaneous attainment.
- Foundation-0/math0 pull request 91 and Foundation-0/ground0 pull request 42: finite single-cut computations in the same model. Not a prior proof.
- Zenodo record doi:10.5281/zenodo.25452732 (partial-transpose rank at Schmidt rank two): concerns the Schmidt rank of a bipartite sum, a different notion. Not relevant.

## Verdict

No work found proves that divisibility of the reduced denominator by the common product suffices for simultaneous saturation for every denominator. Gaps: OpenAlex citation data and the automated arXiv keyword channel were incomplete on this date, as stated above.
