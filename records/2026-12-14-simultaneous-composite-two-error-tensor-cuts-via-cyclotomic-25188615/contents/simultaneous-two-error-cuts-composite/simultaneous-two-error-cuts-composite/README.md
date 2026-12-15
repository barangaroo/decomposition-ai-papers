# Simultaneous Composite Two-Error Tensor Cuts via Cyclotomic Companion Factorization and Exact Beyond-Flattening Tensor and Slice Rank Bounds

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. Preprint, not peer reviewed.

## What this archive contains

This archive accompanies the preprint proving two collections of exact theorems in the two-error tensor approximation model $Y = Z + G + E$ ($2^b Z$ integral, $G \in 2^q \mathbb{Z}$, $\|E\|_F \le \epsilon \|Y\|_F$, $b, q \ge 1$, $d = \gcd(b, q)$, $\rho = q/(b+q) = a/p$ in lowest terms):

1. **Simultaneous composite two-error tensor cuts (Theorems 1--5 and Computational result 1):** an inductive totally unimodular (TU) Euclidean construction in $\{-1, 0, 1\}^{s \times s}$ with universal polynomial determinant $(1 - X)^{s - r}$ (Theorem 1), exact sharp-window $\{-1, 0, 1\}^{p \times p}$ witnesses for all $p = 2^e s$ in $(4^d - 1)^{-1/2} \le \epsilon \le (2\sqrt{NL})^{-1}$ (Theorem 2), universal signed-mixed-radix partial-transpose invariance for arbitrary $Q$-block-circulant matrices and dyadic scalings (Theorem 3), multiplicative cyclotomic band and companion-matrix factorization closing $\varphi(c) = 1$, $d \in \{0, 1, s - 1, s\}$, stride-$g$ reductions, and $s \ge \varphi(c) d$ (Theorem 4), zero-search closure of $p = 2^e r$, $p = 2^\alpha 3^\beta$, $p = 2^e \cdot 3 \cdot r$, and unsplit mixed-radix $\max_\ell s_\ell \in \{4, 6\}$ covering every composite $4 \le p \le 24$ (Theorem 5), plus four explicit integer Range-II building blocks extending exact verification to $p \in \{25, 35, 45, 50\}$ (Computational result 1).
2. **Beyond-flattening ordinary CP tensor rank, cyclic multi-cut bounds, and two-mode slice rank (Theorems 6--9):** a closed-form all-$h$ telescoping CP-rank-$1$ family $Z_{h, t}$ at $\rho = 2/(h+2)$ (Theorem 6), an exact 6-line CP-rank-$1$ error lower bound $\|E\|_\infty (1 + 2\|E\|_\infty) \ge 2^{q - b}$ and $\rho \ge 1/2$ rigidity wall over $\mathbb{C}$ alongside finite-precision $\rho > 2/5$ witnesses (Theorem 7), an all-$h$ cyclic family with real-vs-rational CP-rank separation $R_{\mathbb{R}} = 2 < 3 = R_{\mathbb{Q}}$ at $n = 3, h = 3$ and an all-$n, h$ simultaneous $\lceil hn/(h+1)\rceil$ bound at $\rho = 1/2$ (Theorem 8), and an exact two-mode slice-rank lower bound $\mathrm{sr}_2(Z) \ge \lceil \rho n \rceil$ via $\mathbf{1}$-contraction (Theorem 9; its general-$\epsilon$ counterpart cites OpenAI, *Arithmetic tensor geometry*, Theorem 2.1, p. 6).

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source (`simultaneous-two-error-cuts-composite.md`) and compiled PDF (`simultaneous-two-error-cuts-composite.pdf`). |
| `verify/verify.py` | Clean-room zero-float exact integer/rational verifier (pure Python standard library; refuses `-O`): checks 300 TU matrices (105 polynomial determinants), 184 sharp-window $p = 2^e s$ witnesses (1708 PTs), 48 mixed-radix PT identities, 360 Krylov blocks, 77 $I_w$ companions, 60 $L_1$-eliminations, 346 closed-form composite witnesses across 30 denominators (3368 PTs), 88 Range-II witnesses (528 PTs), and all finite instances for Theorems 6--8. |
| `verify/stress.py` | Adversarial stress and mutation suite (refuses `-O`): 15485 exhaustive Laplace TU minors, 220 independent mod-$p$/`Fraction`-RREF PT rank checks, 12 direct `Fraction` telescoping checks, 10 exhaustive $\rho > 2/5, b + q \le 17$ scans, 9 boundary/excluded-case checks (including $p = 18$ and $p = 30$ composite-$s$ splitting counterexamples), and 22/22 live mutations rejected. |
| `lean/TwoErrorCuts.lean` | Standalone Lean 4.36.0 (leanprover/lean4:v4.36.0) formalization (Init only; zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only): 13 core declarations for Theorems 3, 6, 7, 8 plus 8 auxiliary scalar/termination helpers (21 declarations total). |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `axioms.log`, `optimized_refused.log`, `checksums.log`). |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log across arXiv, OpenAlex, Zenodo, GitHub, Hexagon, Anonymath, and Palomar. |
| `SHA256SUMS`, `LICENSE` | SHA-256 checksums of all other archive files; MIT (code/Lean) and CC BY 4.0 (text/paper) licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`), standard library only; Lean 4.36.0 (leanprover/lean4:v4.36.0) (standalone `lean`, no Mathlib required).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
cd ../lean
lean TwoErrorCuts.lean
```

Runtime on Apple M5 Max (single thread) (Python 3.9.6): `verify.py` 6.64s, `stress.py` 0.34s, `lean TwoErrorCuts.lean` ~6 s.

## What the code and Lean formalization do and do not check

All Python arithmetic is exact (`int`, `fractions.Fraction`) with zero floating-point operations; every success line follows assertions, `-O` is refused on both scripts, and 22/22 live mutations fail. `verify.py` checks finite witness families and the four stored integer Range-II arrays of Computational result 1; it does not check infinite-family proofs or lower bounds on paper (Theorem 9 is proved on paper / cited from OpenAI, Theorem 2.1, p. 6). `lean/TwoErrorCuts.lean` formally proves the 13 algebraic core declarations for Theorems 3, 6, 7, 8 and 8 auxiliary helpers using only `propext`, `Classical.choice`, and `Quot.sound`; matrix rank over $\mathbb{F}$, complex-field reductions, Frobenius sums, and Theorems 1, 2, 4, 5, 9 are proved on paper. Machine paths in `logs/` are scrubbed.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
