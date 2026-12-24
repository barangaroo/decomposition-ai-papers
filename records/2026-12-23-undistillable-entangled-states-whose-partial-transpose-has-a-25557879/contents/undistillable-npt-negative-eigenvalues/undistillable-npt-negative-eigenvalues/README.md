# Undistillable entangled states whose partial transpose has a fraction of negative eigenvalues tending to one, conditional on Faisal’s two-qutrit theorem

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25557879. Preprint, not peer reviewed.

**This is a conditional record.** The undistillability and zero-key conclusions (Theorem 7, Corollary 8, last sentence of Corollary 9) assume Theorem 2(c) and the zero-key statement of Section IX of I. Faisal, arXiv:2611.34921v2, an unrefereed preprint. All other statements, including every matrix and eigenvalue statement, are unconditional.

For every n ≥ 1 the paper constructs a positive definite state ρ_n on C^(3^n) ⊗ C^(3^n), prepared by local operations and shared randomness from n copies of Faisal's two-qutrit Werner state τ = (1579 I − 543 F)/12582, whose partial transpose has exactly 9^n − 8^n negative eigenvalues (Theorem 2). Mixtures keep most of these and have logarithmic negativity growing linearly in the number of copies (Theorem 3); local compression covers every local dimension d with at least d² − 8^⌈log₃ d⌉ negative eigenvalues (Proposition 4). A state undistillable from one copy has at most (d − 2)² negative eigenvalues (Proposition 5, a known bound of Johnston and Kribs, arXiv:0909.3907). Under the input from Faisal's preprint all these states are NPT, undistillable and have zero distillable secret key (Theorem 7). Read paper/undistillable-npt-negative-eigenvalues.pdf or its Markdown source.

## How to verify

Use Python 3.8 or later with its standard library and assertions enabled, from this directory.

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/spectrum.py
    python3 verify/stress.py

The expected output is

    Lemma 1 holds for 6 Werner seeds.
    Closed form of rho_n agrees entrywise on 9, 81, 16, 256, 64 basis vectors.
    Qutrit seed: 1, 17, 217, 2465 negative eigenvalues for n = 1..4.
    The sigma_(n,k) inequalities hold for all seeds; corner bound 164 at d = 26.
    rho_n^Gamma: 1, 17, 217 negative eigenvalues for n = 1, 2, 3.
    rho_n positive definite; sigma_(3,1)^Gamma: 217 negative eigenvalues.
    Other seeds: 31 (d0=4, n=2); 1 (d0=5, n=1); 1 (d0=7, n=1); 1 (d0=8, n=1).
    Corners d = 4..9: 1, 1, 4, 5, 8, 17 negative eigenvalues.
    Corner d = 26: 180 negative eigenvalues (bound 164).
    Third recomputation (Sylvester inertia) agrees for n = 1, 2.
    Corners d = 4..9 by Sylvester inertia: 1, 1, 4, 5, 8, 17.
    Boundary cases hold; rejected 10 mutations; python -O refused.

On an Apple M5 Max with one process the recorded runs took about 2 s, 14 s and 4 s; logs/ holds the timings of the archived run.

verify/check.py evaluates the formulas of the proofs in exact rational arithmetic, including an entry-by-entry comparison of the LOCC mixture with the closed form of the partial transpose. verify/spectrum.py is independent of those formulas: it builds each matrix from its definition, computes characteristic polynomials of the connected blocks with Berkowitz's division-free algorithm and locates every eigenvalue exactly with Descartes' rule of signs (exact because a real symmetric matrix has real eigenvalues). verify/stress.py recomputes the small cases a third way by Sylvester inertia, checks boundary cases, rejects 10 mutations and confirms that all three programs refuse to run under python -O. The programs check finite cases only. They do not check Faisal's certificate or lemmas, the statements for all n and d, or Propositions 5 and 6, which are proved on paper.

paper/figures/make_fig1.py draws Figure 1 from exact values (fig1_data.json). PRIOR_WORK_SEARCH_2026-12-23.md records the dated literature search. SHA256SUMS covers every other file in this archive, including the replay logs; logs/checksums.log comes from the extraction used to produce the logs. The text is licensed CC BY 4.0 and the code is MIT licensed. Text and code were produced with substantial help from AI systems; the author directed the work.
