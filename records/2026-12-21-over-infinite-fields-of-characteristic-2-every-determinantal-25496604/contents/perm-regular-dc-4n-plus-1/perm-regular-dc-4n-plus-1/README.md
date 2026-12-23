# Over infinite fields of characteristic ≠ 2, every determinantal representation of the n×n permanent has size ≥ 4n+1 for 5≤n≤7

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. DOI: reserved at upload. Preprint, not peer reviewed.

## What this archive contains

The paper proves (Theorem 1): for n ∈ {5, 6, 7, 8} and every infinite field 𝔽 of characteristic ≠ 2, every *regular* determinantal representation det(A₀ + A₁(X)) = perm_n(X) (A₀ constant of rank m − 1, A₁ linear) has size m ≥ 4n + 1, that is 21, 25, 29, 33. By von zur Gathen's Theorem 3.1 (Linear Algebra Appl. 96, 1987) every representation over such a field is regular, so dc_𝔽(perm_n) ≥ 4n + 1 for all representations (Corollary 3). The largest bounds known to us that hold over all these fields were 20, 23, 26 for n = 5, 6, 7 (Hofmann, arXiv:2612.23453). For n = 8 the bound 33 is not new: it follows from Theorem 2.2 of Xu (hexagon:2612.04673v1, 20 December 2026) applied at the identity matrix (Remark after Theorem 1), which gives only 14, 19, 26 for n = 5, 6, 7 (25 for n = 7 in characteristic 3); in characteristic 0 it also follows from a public Lean proof of dc ≥ ⌈n²/2⌉ + 1 (Dugongue/MathProofs). Our n = 8 case is only an independent recheck. Consequences: every algebraic branching program (edges labelled by affine linear forms) computing perm_n over such a field has at least 4n + 2 vertices (Corollary 2). Over ℂ, Mignon–Ressayre give 18 and 25 for n = 6, 7. Not new: over subfields of ℝ for n ≥ 6 (Yabe's (n−1)²+1 is larger), and for n = 5 in characteristic 0 (a public Lean development states dc ≥ 21 for all representations). The proof is computer-assisted.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (the case table printed by `verify/check.py`). |
| `verify/check.py` | Runs the three component scripts below (each must exit 0 and print its final line) and asserts the arithmetic of the case table of Section 4 (52 sizes s, 76 arguments). |
| `verify/small_n567.py` | Witnesses Q₁–Q₅, P_n, R₅, R₇, X_a–X_i; the identities of the Z₃,₄, S_C and P_Z lemmas; the characteristic-3 data of Lemma 20; exhaustive case checks for n = 5 (and parts of n = 6, 7). |
| `verify/blocks_67.py` | Lemma 17 identities, Lemma 28, the certificates of Lemmas 26 and 27, witnesses W₆, W₇, R₇ ⊕ I₁, case checks for n = 6, 7, 8. |
| `verify/certs_char35.py` | The certificates of Lemma 19 for Z₄,₇ and Z₅,₈ over 𝔽₃ and 𝔽₅ (Gröbner bases in Singular, and for m = 7 also in SymPy). |
| `verify/stress.py` | Recomputation by other routes (Hessian minors and full Hessians with Ryser permanents, the Hessian at the identity, interpolated cubic terms, fresh evaluation ranks, Gröbner bases in Macaulay2, determinants over 𝔽_p[t]), sampled case checks, boundary cases, and 48 rejected mutations. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 with SymPy (tested with 1.14), Singular (on `PATH` or in `$SINGULAR`) and, for `stress.py`, Macaulay2 (`M2` on `PATH` or in `$M2`). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3.12 with SymPy 1.14, Singular 4.4, Macaulay2 1.26), `check.py` takes 24 s and `stress.py` 35 s. Their last lines, printed only after all assertions hold, are

```
check.py: all assertions held: three component scripts and the case table of Section 4
stress.py: all assertions held: witnesses, kernels, cubic terms, certificates (eval, Macaulay2, lines), samples, boundary cases, 48 mutations rejected
```

## What is not checked by code

The lemmas are proved on paper; the programs do the finite computations the proofs call for (determinants, ranks, case enumerations, Gröbner bases) and recompute them. They do not check the paper's arguments, nor von zur Gathen's theorem used for Corollary 3.
