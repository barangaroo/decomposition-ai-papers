# Real symmetric tensors of order d and real border rank at most d+1 have equal ordinary and symmetric border rank

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. Preprint, not peer reviewed.

## What this archive contains

This archive accompanies the preprint proving that for every order $d \ge 3$, every dimension $n \ge 1$, and every real symmetric tensor $T \in \operatorname{Sym}^d(\mathbb{R}^n)$,
$$\underline{R}_{\mathbb{R}}(T) \le d + 1 \implies \underline{R}_{s,\mathbb{R}}(T) = \underline{R}_{\mathbb{R}}(T),$$
where $\underline{R}_{\mathbb{R}}(T)$ is the ordinary real border rank and $\underline{R}_{s,\mathbb{R}}(T)$ is the real-weighted symmetric border rank (limits of real linear combinations $\sum c_k v_k^{\otimes d}$, $c_k \in \mathbb{R}$, $v_k \in \mathbb{R}^n$). The companion preprint by the same author (doi:10.5281/zenodo.25544780, version 1; Theorem 1, Lemma 9, Proposition 10) proves this equality over $\mathbb{R}$ for $\underline{R}_{\mathbb{R}}(T) \le d$, for $n \le 2$, and for $n \ge 4$ at $\underline{R}_{\mathbb{R}}(T) \le d + 1$; this paper treats the remaining concise ternary case $n = 3, \underline{R}_{\mathbb{R}}(T) = d + 1$ for all $d \ge 3$. The case $d = 3$ is also contained in Seigal, arXiv:1801.05377v1, Proposition 4.6 (see Section 1 of the paper).

| Path | Content |
|---|---|
| `paper/` | The preprint: Markdown source (`real-border-comon-d-plus-1.md`) and compiled PDF (`real-border-comon-d-plus-1.pdf`). |
| `lean/RealBorderComonCore.lean` | Lean 4.36.0 + Mathlib formalization (23 checked declarations, zero `sorry`, zero `native_decide`, standard axioms only): Weierstrass $4$-cube identity, $8 \times 8$ Koszul–Ottaviani (Aronhold) matrix border-rank $> 3$ obstruction and four integer Pfaffian adjugates, cubic real-splitting irreducibility, Petersen graph $KG(5, 2)$ $4$-slot obstruction, II.3b Brahmagupta–Fibonacci and local-ring elimination, $Q_3$ regular $(2m-1)$-gon identity, Macaulay Sperner bound, and Way 2 commuting-surjection lemma. |
| `verify/verify.py` | Pure-stdlib, zero-float exact `int`/`Fraction` Python verifier checking Weierstrass $4$-cube limit, $8 \times 8$ Koszul–Ottaviani Pfaffians ($4$ families + $4$ calibrations), cubic Hessians ($6$ identities), Petersen $KG(5, 2)$ ($1024$ colorings + $5$-cycle), II.3b $2$-slot $W^\perp$ and elimination, $5$-conic smoothability ($64$ exact Sturm checks), Macaulay–Sperner arithmetic ($k = 5..30$; the weak Lefschetz property itself is cited, not checked), binary real-rank-$d$ decompositions ($d = 3, 4, 5, 6$), and Category II catalecticant ranks ($d = 4, 5, 6$). |
| `verify/stress.py` | Independent adversarial stress and mutation script: 4 independent recomputations ($8 \times 8$ Koszul–Ottaviani matrix rebuilt from its definition without code from `verify.py`, BFS bipartiteness, rational IVT root brackets, mod-$10007$ catalecticant ranks), 5 boundary/excluded cases (including $KG(4, 2)$ having $8$ proper $2$-colorings and imaginary Fermat), 10/10 targeted mutations rejected, and `python3 -O` refusal checks. |
| `logs/` | Fresh-unzip run logs for `verify.py`, `stress.py`, `python3 -O` refusals, `SHA256SUMS` verification, and Lean 4.36.0 `#print axioms` output (`axioms.log`). |
| `PRIOR_WORK_SWEEP_2026-12-23.md` | Dated primary-source prior-work search log (2026-12-23). |
| `SHA256SUMS`, `LICENSE` | SHA-256 checksums of all other archive files; CC BY 4.0 (text/paper) and MIT (Python/Lean code). |

## How to verify

### Python verification (exact arithmetic, standard library only)

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`); no external packages required.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
python3 -O verify.py   # must exit nonzero with RuntimeError
python3 -O stress.py   # must exit nonzero with RuntimeError
```

Expected final lines:

```text
Exact verification complete: Weierstrass limit, Koszul-Ottaviani Pfaffians (4 families + 4 calibrations), cubic Hessians (6 identities), Petersen KG(5,2) (1024 colorings), II.3b 2-slot obstruction, 5-conic smoothability (64 exact Sturm checks), Macaulay-Sperner arithmetic (k=5..30), and 4 normal forms (d=4,5,6) all verified.
Stress verification complete: independent recomputations, boundary checks, 10 mutations rejected, and python -O refusal all verified.
```

### Lean 4 formal verification

Requirements: Lean 4.36.0 with Mathlib (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From any Lean 4.36.0 + Mathlib project root, run:

```bash
lake env lean lean/RealBorderComonCore.lean
```

The file compiles with zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and only subsets of the standard Lean axioms `[propext, Classical.choice, Quot.sound]` across all 23 declarations (recorded in `logs/axioms.log`).

### Measured runtimes

Hardware and toolchain: Apple M5 Max (macOS 27.2.1), Python 3.15.3, Lean 4.36.0 (Mathlib rev fc4f59e5).

- `verify/verify.py`: 0.07 s
- `verify/stress.py`: 0.26 s
- `lean/RealBorderComonCore.lean`: 9.78 s

## What the code and Lean files check and do not check

- **Lean 4 checks** the exact $4$-cube Weierstrass polynomial identity (Lemma 2), the complete rank-$\le 3$ determinant vanishing and Euclidean-closure border-rank $> 3$ obstruction of the $8 \times 8$ Koszul–Ottaviani matrix plus all four integer Pfaffian adjugate identities (Lemma 10), real irreducibility of $x^2 + y^2$ and $K x(x^2 + y^2)$ (Remark 1), the $4$-slot Petersen graph obstruction (Proposition 11), the Brahmagupta–Fibonacci and local-ring elimination identities for II.3b (Proposition 12), the all-$m$ regular $(2m-1)$-gon identity on $Q_3$ (Theorem 5, Case 3a), the all-$k \ge 5$ Macaulay Sperner inequality (Lemma 3 helper), and the abstract commuting-surjection constant-subspace lemma for Way 2 (Proposition 4).
- **Lean 4 does not check** the projective algebraic-geometry and Hilbert-scheme limit arguments (Hilbert–Chow support closedness, implicit-function-theorem real smoothings on $Q_4$ and $Q_5$, the weak Lefschetz application of Boij–Migliore–Miró-Roig–Nagel arXiv:2406.17943v1 Theorem 4.1, the statements used from the companion preprint doi:10.5281/zenodo.25544780 (restated in Section 1.2 of the paper), the $\mathrm{GL}_3(\mathbb{R})$ Category II orbit classification, the support argument in the proof of Lemma 9, or the $d \ge 5$ degree induction). All of these are proved on paper in Section 3 of the preprint, or cited.
- **Python scripts check** exact rational/polynomial identities, Pfaffians, Hessians, exhaustive Petersen colorings, Sturm real-root counts, catalecticant ranks, 4 independent recomputations, 5 boundary/excluded cases, `python3 -O` refusal, and 10/10 adversarial mutations. All arithmetic is exact (zero floats), and every printed line follows an assertion. Machine paths in `logs/` are replaced by placeholders.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
