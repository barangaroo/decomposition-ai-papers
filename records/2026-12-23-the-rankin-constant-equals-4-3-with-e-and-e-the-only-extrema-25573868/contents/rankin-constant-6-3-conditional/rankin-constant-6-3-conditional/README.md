# The Rankin constant γ₆,₃ equals 4/√3, with E₆ and E₆* the only extremal lattices, conditional on Li's value of γ₅,₂

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI: 10.5281/zenodo.25573868. Preprint, not peer reviewed.

**Conditional result.** Assuming the value γ₅,₂ = 16^(1/5) from Theorem 1.6 of Zhixing Li, arXiv:2611.30885v1, an unrefereed preprint, the paper proves that the Rankin constant γ₆,₃ equals 4/√3 and that a 6-dimensional lattice attains it if and only if it is similar to E₆ or E₆*. Under the same assumption it gives the Bergé–Martinet constant γ'₆,₃ = 4/√3 and the constant c₆,₃ = 81/2 of Sawatani, Watanabe and Okuda (Section 2). The strongest unconditional bounds in the literature are 4/√3 ≤ γ₆,₃ ≤ √6 (Sawatani, Watanabe and Okuda, J. Théor. Nombres Bordeaux 22 (2010), Proposition 3.2). Section 2.1 of the paper states the assumed theorem, its status and where it is used.

Contents: `paper/` (Markdown source, PDF and the figure script), `verify/check.py` and `verify/stress.py` (exact checks), `logs/` (fresh-unzip run logs), `PRIOR_WORK_SWEEP_2026-12-23.md` (the prior-work search), `LICENSE`, `SHA256SUMS`.

## How to verify

From the unpacked directory, with Python 3.8 or later and assertions enabled (standard library only):

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py

Expected output of `verify/check.py`:

    [OK] 0. AST zero-float audit passed (0 float literals, 0 float/sqrt calls).
    [OK] 1. H-model simple roots and dual basis verified against E_6 Cartan matrix (det = 3).
    [OK] 2. Seven pairwise non-similar 6D perfect forms checked (det, FP min, kissing, Q-rank 21, exact gamma_6^6).
    [OK] 3. Exact FP shells of E_6* up to 10/3 (54/72/432) and explicit 27-pair H-model verified.
    [OK] 4. All exact operator identities verified (6*I_H, all 36 roots, all 216 pairs, canonical pair).
    [OK] 5. All 2925 Shell-1 triples classified: 45 det^2=0, 2160 det^2=4/3, 720 det^2=2.
    [OK] 6. All integer/rational inequalities and 4-corner det bounds verified.
    [OK] 7. Lower bound A_3 subset E_6 verified (det = 4 => gamma_{6,3}(E_6) = 4/sqrt(3)).
    [OK] 8. Mutation tests: 4/4 corrupted checks rejected.
    All 8 check groups succeeded in exact arithmetic.

Expected output of `verify/stress.py`:

    A. Seven perfect forms recomputed by Cauchy-Schwarz box enumeration: minima, kissing numbers 72/54/60/44/42/42/42, rank 21, gamma^6 values agree.
    B. Shells of E6* up to squared norm 10/3 recomputed: 54, 72, 432 vectors.
    C. Lemma 3.2 identities recomputed in integer root coordinates: 36 roots, 216 pairs.
    D. 2925 triples: det(3G_N) = 0 (45), 36 (2160), 54 (720); every nonzero value divisible by 18; det^2 = 2 triples align to inner products +1/3.
    E. Boundary: E6* attains the threshold 4096/243; H <= 2 on a 1/6-grid with maximum 2 (attained at s = alpha = beta = gamma = 1).
    F. Mutations: 6/6 corrupted inputs rejected.
    All stress checks succeeded.

Each run took under two seconds on an Apple M5 Max with one process; `logs/` holds the timed fresh-unzip replay. Both programs work in exact integer and rational arithmetic, share no code, and refuse to run under `python3 -O`. They check the finite inputs of the proof: the seven perfect forms in dimension six, the shells and minimal vectors of E₆*, the two families of identities among minimal vectors, all triples of minimal vectors and every numerical inequality. They do not check the analytic arguments, which are proved on paper, or the cited theorems (Li's theorem, Voronoi's covering by perfect cones, the count of perfect forms, Rankin's attainment theorem).

The paper text is licensed CC BY 4.0 and the code MIT (see `LICENSE`). Text and code were produced with substantial help from AI systems; the author directed the work.
