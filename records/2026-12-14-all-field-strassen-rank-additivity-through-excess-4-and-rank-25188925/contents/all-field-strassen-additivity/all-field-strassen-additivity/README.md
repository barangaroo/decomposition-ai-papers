# All-Field Strassen Rank Additivity through Excess 4 and Rank 8, Exact Binary Rank of $\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)$, and Sharp Binary Waring Thresholds

Aditya Reddy Pullagurla (decomposition.ai), 14 December 2026. Preprint, not peer reviewed.

## What this archive contains

This archive accompanies the preprint establishing Strassen's direct-sum rank additivity over **every** field $\mathbb{K}$ (all characteristics, finite or infinite, including $\mathbb{F}_2$) through rank excess $e_r \le 4$, maximum mode rank $d \le 3$, single-summand rank $R_{\mathbb{K}} \le 8$, total rank $R_1 + R_2 \le 17$, and every $a \times 3 \times 3$ format (closing the open case noted in Remark 1.3 of Buczyński--Postinghel--Rupniewski, arXiv:1902.06582v2, and lifting the CP-rank excess-gap theorem of Li, arXiv:2611.04502v1, to arbitrary fields without maximal-rank bounds for $d \ge 4$). Combining this theorem with a Lean 4.36.0 kernel proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ yields $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)) = 15$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8) = 14$, and all-field $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$. In contrast, we determine sharp binary Waring additivity thresholds in $\mathcal{C}_3(\mathbb{F}_2^n) \subseteq \mathrm{TS}^3(\mathbb{F}_2^n)$ and $\mathbb{F}_2[x_1,\dots,x_n]_3$ via punctured Reed--Muller codes $\mathrm{RM}(n-4,n)^*$ and $\mathrm{RM}(n-3,n)^*$.

| Path | Content |
|---|---|
| `paper/` | The preprint: Markdown source (`all-field-strassen-additivity.md`) and compiled PDF (`all-field-strassen-additivity.pdf`). |
| `lean/AllFieldAdditivity.lean` | Standalone Lean 4.36.0 formalization (2,888 lines, zero Mathlib dependencies, 26 audited public theorems, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only): two-mode and constrained hook retraction bounds, Karatsuba $3$-term pencil identity, $2 \times 2$ and diagonal $3 \times 3$ hyperplane rank-$1$ spanning, $3 \times 3 \times 3$ and $4 \times 3 \times 3$ border-clearing and alignment reductions, matroid-union partition bound, $c_{re}$ and rank-$8$ / sum-$17$ reductions, complete proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$, and binary Waring witnesses in $\mathcal{C}_3(\mathbb{F}_2^n)$ and $\mathbb{F}_2[x]_3$. |
| `lean/lean-toolchain` | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`). |
| `verify/verify.py` | Pure-stdlib, zero-float exact Python verifier checking all $5$ exact suites: $\mathbb{F}_2$ $3 \times 3 \times 3$ classification (6 regular classes, 762 regular spaces, 3 rank-$6$ orbits, 384 all-rank-$2$ singular spaces), all 43,435 codimension-$2$ subspaces of $\mathbb{F}_2^{3 \times 3}$ (6,419 bad, 37,016 good, max all-bad dimension $3$), finite-field instantiations of all-field constructions, exhaustive check of all 116,280 $7$-multisets for $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$, and exhaustive sweep of all 4,194,304 codewords of $\mathrm{RM}(2,6)^*$ (14 saving codewords) plus $\mathrm{RM}(1,4)^*$ for formal cubics. |
| `verify/stress.py` | Independent adversarial stress and mutation suite: $4$ independent recomputations (including $16{,}807$ $5$-tuples for $\mathbb{F}_8$, $1{,}000$ integer-polynomial trials for $T_4$, $155$ dual $2$-spaces in $\mathbb{F}_2^5$, and $32{,}768$ subsets of $\mathbb{F}_2^4 \setminus \{0\}$), boundary cases, 14/14 corrupted-witness mutations rejected, and `python3 -O` refusal checks on both scripts. |
| `logs/` | Fresh-unzip run logs for `verify.py`, `stress.py`, `python3 -O` refusals, `SHA256SUMS` verification, Lean 4.36.0 build (`lean.log`), and `#print axioms` output (`axioms.log`). |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated primary-source prior-work sweep (2026-12-14) across arXiv, CrossRef, OpenAlex, Zenodo, Hexagon, Palomar, GitHub, and web. |
| `SHA256SUMS`, `LICENSE` | SHA-256 checksums of all other archive files; CC BY 4.0 (text/paper) and MIT (Python/Lean code). |

## How to verify

### Python verification (exact arithmetic, standard library only)

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`); no external packages required.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
python3 -O verify.py   # must exit nonzero with RuntimeError
python3 -O stress.py   # must exit nonzero with RuntimeError
```

Expected summary lines:

```text
=== ALL 5 VERIFICATION SUITES PASSED (<t>s) ===
=== ALL 4 STRESS SUITES PASSED (<t>s) ===
```

### Lean 4 formal verification (zero Mathlib)

Requirements: Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, no Mathlib required). From the archive root, run:

```bash
lean lean/AllFieldAdditivity.lean
```

The file compiles with exit code `0`, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and only subsets of the standard Lean axioms `[propext, Classical.choice, Quot.sound]` across all 26 public theorems (archived in `logs/axioms.log`).

### Measured runtimes

Hardware and toolchain: Apple M5 Max (macOS 27.2.1), Python 3.9.6, Lean 4.36.0 (zero Mathlib).

- `verify/verify.py`: ~3.69 s
- `verify/stress.py`: ~0.14 s
- `lean lean/AllFieldAdditivity.lean`: ~11.50 s

## What the code and Lean files check and do not check

- **Lean 4 checks** Lemmas 1a--1c (retraction bounds), Lemma 2a (Karatsuba $3$-term identity), Lemma 4a and the diagonal cases of Lemma 4b (hyperplane rank-$1$ spanning), Lemmas 5a--5d ($3 \times 3 \times 3$ and $4 \times 3 \times 3$ algebraic reductions), Lemma 7a (matroid-union partition inequality), Lemmas 9a--9d ($c_{re}$, $e_r \le 4$, $R \le 8$, $R_1 + R_2 \le 17$ arithmetic reductions), Lemmas 10a--10c and Theorem 10 (complete formal proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$), Lemmas 12a--12d ($\det_3$ exact rank $7$ and binary symmetric-cube witnesses), and Lemmas 14a--14b (formal cubic polynomial witnesses).
- **Lean 4 does not check** the paper proofs of Proposition 2 (induction using Frobenius normal form), Theorem 3 (combining BPR Lemma 3.16, Edmonds' matroid union theorem, Lemma 1c, and Proposition 2), the general-$M$ reduction of Lemma 4b, Theorem 6 (case analysis for $a = 1, \dots, 9$), Theorem 7 (combining Edmonds' matroid union theorem, Theorem 6, and Ja'Ja'--Takche 1986), Theorem 9 (field-free audit of Li arXiv:2611.04502v1 Section 4 and Rupniewski arXiv:2209.11040v1 Section 6), Corollary 11, or the general-$n$ Reed--Muller duality in Theorem 12 and Proposition 14. All of these are proved on paper in the preprint.
- **Python scripts check** exact finite enumerations over $\mathbb{F}_2$ (Computational results 8a, 8b, and 13, independent $116{,}280$-multiset lower bound for Theorem 10, exact $n = 4$ polynomial rank in Proposition 14), finite-field instantiations, independent recomputations, boundary cases, `python3 -O` refusal, and 14/14 adversarial mutations.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
