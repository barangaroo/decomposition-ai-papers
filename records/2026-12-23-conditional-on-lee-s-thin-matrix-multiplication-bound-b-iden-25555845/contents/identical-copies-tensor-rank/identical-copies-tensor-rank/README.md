# Conditional on Lee's thin matrix multiplication bound, b identical tensor copies can have rank at most about √b times one copy

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25555845. Preprint, not peer reviewed.

This archive accompanies the paper in paper/identical-copies-tensor-rank.pdf (Markdown source beside it). The paper studies the rank of b identical copies of a three-tensor placed in disjoint coordinates.

- Conditional input: Theorem 1, Corollaries 2 and 3 and Theorem 4(b) assume Hypothesis (L), the case alpha = 1/10 of Keewoo Lee's Theorem 1.1 (arXiv:2612.07975v2, December 2026, not refereed; Lean formalization at github.com/keewoolee/thin-matmul-lean, not rebuilt by us): thin matrix multiplication <N, N, floor(N^(1/10))> has rank at most C0 N^2 over every field. See Section 2.1 of the paper. All other results are unconditional.
- Theorem 1 and Corollary 2 (assuming (L)): over every field, for every B and every delta > 0, there are tensors of arbitrarily large rank whose b copies have rank at most (1 + delta) sqrt(b) times the rank of one copy, for all b up to B. The same holds for symmetric tensors under ordinary rank and under weighted symmetric rank (Corollary 3 prescribes the dimension).
- Theorems 4 and 5: for complex or real tensors with algebraically independent entries and sorted dimensions x <= y <= z, the rank of k copies is at least (x/24) min(ky, sqrt(kyz)) (unconditional), and, assuming (L), this order is attained once x >= k^10 binom(k, floor(sqrt k)).
- Theorem 6: over every field, every r >= 992,000 is the rank of a tensor whose two copies have rank at most 2r - max(42, ceil(r/25000)); at r = 992,000 the joint rank is at most 1,983,958.
- Theorem 7 and Corollary 8: at prescribed rank excess e the largest two-copy saving is e - O(e^(3/4)). The upper bound e for two copies was known (Jianze Li, arXiv:2611.04502v1, Theorem 3.1; all fields in doi:10.5281/zenodo.25188925, Theorem 9(1), not refereed).

All theorems are proved on paper in the PDF. The programs below check finite instances of the identities, counts and constants used in the proofs. They do not check the proofs.

## How to verify

From the unpacked directory run the following with Python 3.10 or later and assertions enabled. Only the standard library is used.

    shasum -a 256 -c SHA256SUMS
    python3 verify/prescribed_rank.py
    python3 verify/prescribed_rank_independent.py
    python3 verify/excess.py
    python3 verify/excess_independent.py
    python3 verify/subset_identity.py
    python3 verify/subset_independent.py
    python3 verify/generic.py
    python3 verify/generic_independent.py
    python3 verify/stress.py

The last lines of output are

    Theorem 6 constants: rank 992000, saving 42, joint bound 1983958.
    Exhaustive slice extensions 2304
    24 size checks and the difference sets at two endpoints agree.
    Binary lists 4096
    108 exact tagged maps, 49700 target monomials, integral symmetry identity
    placed 1944 slices in the list span over Q and three prime fields, 4320 symmetry coordinates
    1332 filtered row systems, quotient inequalities, contraction constants
    320 determinant systems, 32 projector triples, 6000 ordered box inequalities
    Rejected 34 mutations (6 built-in controls, 28 source edits).
    Refused -O in all 9 programs; boundary cases and closed form (supremum 1/1240) checked.

Each program took at most 10 seconds on an Apple M5 Max (one process). The logs in logs/ record the full output and timings of a run from a fresh extraction of this archive; SHA256SUMS covers every other file. Every program refuses to run under python3 -O, because its checks are assertions. verify/stress.py applies 34 mutations and checks that each is rejected.

What the programs check: integer identities with formal symbols for the grid sum of Section 6, the subset identity of Lemma 14 and the several-orderings sum of Lemma 23; slice containment by exact elimination over Q, F2, F3 and F5; the numerical constants of Theorems 6 and 7; and small exact models of Lemmas 19, 20, 22, 24 and Proposition 16. What they do not check: the general arguments, the existence statements over infinite fields, and Hypothesis (L), which the square-root bound assumes.

## Contents

- paper/: the paper (PDF and Markdown source) and paper/figures/make_fig1.py, which draws Figure 1 from exact values.
- verify/: the nine programs.
- logs/: fresh-extraction run logs.
- PRIOR_WORK_SWEEP_2026-12-23.md: the dated prior-work search log.

The text is licensed CC BY 4.0 and the code MIT (see LICENSE). Text and code were produced with substantial help from AI systems. The author directed the work.
