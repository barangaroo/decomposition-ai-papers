# Strassen's rank additivity holds over every field when one tensor has rank at most eight, with exact binary ranks and Waring thresholds

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. Version 2 of the Zenodo record 10.5281/zenodo.25188924 (this version: 10.5281/zenodo.25586963; version 1: 10.5281/zenodo.25188925). Preprint, not peer reviewed.

## What this archive contains

This archive accompanies a preprint on Strassen's direct-sum rank additivity $R_{\mathbb{K}}(T_1 \oplus T_2) = R_{\mathbb{K}}(T_1) + R_{\mathbb{K}}(T_2)$ over **every** field $\mathbb{K}$ (all characteristics, finite or infinite, including $\mathbb{F}_2$). It proves additivity when one summand is an $a \times 3 \times 3$ tensor or has rank at most $6$ (Theorem 7), and, over every field, the excess criteria of Li (arXiv:2611.04502v1, stated there over $\mathbb{R}$ and $\mathbb{C}$): additivity when the smaller rank excess is at most $4$, when one summand has all flattening ranks at most $3$, when one summand has rank at most $8$, or when the ranks sum to at most $17$ (Theorem 9). With a Lean 4.36.0 proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$ (Theorem 10) this gives $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_2[x]/(x^4)) = 16$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times M_2(\mathbb{F}_2)) = 15$, $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4) \times \mathbb{F}_8) = 14$ and, over every field, $R_{\mathbb{K}}(M_{\langle 2,2,2\rangle} \oplus S) = 7 + R_{\mathbb{K}}(S)$ (Corollary 11). It also determines sharp binary Waring additivity thresholds through punctured Reed--Muller codes (Section 5); the identification of the kernels with punctured Reed--Muller codes is a form of the correspondence of Amy and Mosca (doi:10.1109/TIT.2019.2906374). The rank-eight case of Theorem 9 is proved through Theorem 3 of our later record doi:10.5281/zenodo.25571820, a preprint by the same author.

**Version 2.** Step 3 of the version 1 proof of Theorem 9 used the rank formula of a one-element digestion (Rupniewski, arXiv:2209.11040v1, Lemma 6.3.3(i) and Corollary 6.3.5(iv)), which our later record doi:10.5281/zenodo.25571820 shows can fail over every field (its Theorem 1). Version 2 proves Theorem 9, with its statement unchanged, from Theorem 3 of that record, whose proof uses no digestion; one case of Theorem 7(2) is moved to the same result. The prose proof of Lemma 4a now names the correct map ($X \mapsto M^T X$). The proof of Theorem 3 was amended (a projection onto $C'$ is written out, and the two-matroid union rank formula is now derived from Theorem 1c of Edmonds and Fulkerson), and Section 4 corrects version 1's field-size condition $|\mathbb{K}| \ge 5$ for $R_{\mathbb{K}}(\mathbb{K}[x]/(x^4)) = 7$ to a sourced sufficient condition $|\mathbb{K}| \ge 6$. The statements are otherwise unchanged. Version 2 also credits earlier sources not cited in version 1: Bremner and Hu (arXiv:1206.5179v1) for the three orbits of rank $6$ in Computational result 8a, Lavrauw, Pavan and Zanella (doi:10.1080/03081087.2012.701299) for the case $a = 3$ of Theorem 6, and the orbit catalogue of Khoruzhii, Gelß and Pokutta (doi:10.5281/zenodo.23725762), which contains the value of Theorem 10; after the first referee pass also Amy and Mosca and Heyfron and Campbell (doi:10.1088/2058-9565/aad604) for Theorem 12(1), Song, Zheng and Huang (doi:10.1137/21M1431424) for Proposition 2, and Edmonds and Fulkerson (doi:10.6028/jres.069B.016, Theorem 1c) for the matroid union step. No Lean theorem and no computation depended on the digestion formula: `lean/` and `verify/` are byte-for-byte those of version 1.

| Path | Content |
|---|---|
| `paper/` | The preprint: Markdown source (`all-field-strassen-additivity.md`), compiled PDF (`all-field-strassen-additivity.pdf`) and `figures/` (the script `make_fig1.py` that writes the TikZ source `fig1.tex` of Figure 1). |
| `lean/AllFieldAdditivity.lean` | Standalone Lean 4.36.0 formalization (2,888 lines, no Mathlib, 26 audited public theorems, no `sorry`, `admit` or `native_decide`, axioms within `[propext, Classical.choice, Quot.sound]`): retraction bounds, the Karatsuba $3$-term pencil identity, $2 \times 2$ and diagonal $3 \times 3$ hyperplane spanning, $3 \times 3 \times 3$ and $4 \times 3 \times 3$ border-clearing identities, the matroid-union partition inequality, the arithmetic Lemmas 9a--9d, the proof of $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$, and binary Waring witnesses. Unchanged from version 1. |
| `lean/lean-toolchain` | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`). |
| `verify/verify.py` | Exact Python verifier (standard library only, no floating point), $5$ suites: the $\mathbb{F}_2$ $3 \times 3 \times 3$ classification (6 regular classes, 762 regular spaces, 3 rank-$6$ orbits, 384 all-rank-$2$ singular spaces), all 43,435 codimension-$2$ subspaces of $\mathbb{F}_2^{3 \times 3}$ (6,419 not spanned by rank-$1$ matrices, 37,016 spanned), finite-field instances of the all-field constructions, all 116,280 multisets of $7$ functionals for $R_{\mathbb{F}_2}(\mathbb{F}_2[x]/(x^4)) = 8$, and all 4,194,304 codewords of $\mathrm{RM}(2,6)^*$ (14 saving codewords) plus $\mathrm{RM}(1,4)^*$. Unchanged from version 1. |
| `verify/stress.py` | Stress and mutation suite: independent recomputations, boundary cases, 14 corrupted witnesses rejected, and `python3 -O` refusal of both scripts. Unchanged from version 1. |
| `logs/` | Fresh-unzip run logs of `verify.py`, `stress.py`, the `python3 -O` refusals and the `SHA256SUMS` check, the Lean build (`lean.log`), `#print axioms` output (`axioms.log`) and a source scan (`lean_scan.log`). |
| `PRIOR_WORK_SWEEP_2026-12-24.md` | Dated search log for version 2 (queries, channels, relevant hits and verdicts). |
| `SHA256SUMS`, `LICENSE` | SHA-256 checksums of all other files; MIT for code (`verify/`, `lean/`, `paper/figures/`), CC BY 4.0 for text. |

## How to verify

### Python verification (exact arithmetic, standard library only)

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`); no external packages. The recorded runs used Python 3.15.3.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
python3 -O verify.py   # must exit nonzero with RuntimeError
python3 -O stress.py   # must exit nonzero with RuntimeError
```

Expected summary lines:

```text
=== ALL 5 VERIFICATION SUITES PASSED (<t>s) ===
=== ALL 4 STRESS SUITES PASSED (<t>s) ===
```

### Lean 4 (no Mathlib)

Requirements: Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). From the archive root:

```bash
lean lean/AllFieldAdditivity.lean
```

Expected: exit code `0`, no errors and no warnings. `logs/axioms.log` lists `#print axioms` for the 26 public theorems; each depends only on axioms among `propext`, `Classical.choice` and `Quot.sound`. `logs/lean_scan.log` shows that the only match for `sorry`, `admit`, `native_decide` or `axiom` in the source is a sentence of the header comment.

### Measured runtimes

On an Apple M5 Max (macOS 27.2.1): `verify/verify.py` 0.87 s, `verify/stress.py` 0.12 s, `lean lean/AllFieldAdditivity.lean` 16.13 s (wall clock, from a fresh unzip).

## What the code and the Lean file check, and what they do not

- **Lean checks** Lemmas 1a--1c, 2a, 4a, the diagonal cases of 4b, 5a--5d, 7a, 9a--9d, 10a--10c, Theorem 10, Lemmas 12a--12d and 14a--14b.
- **Lean does not check** the paper proofs of Proposition 2, Theorems 3, 6 and 7, the general case of Lemma 4b, Theorem 9 (which in version 2 rests on Theorem 3 of doi:10.5281/zenodo.25571820, Theorem 7(1) and Lemmas 9a--9d), Corollary 11, or the general-$n$ Reed--Muller arguments of Theorem 12 and Proposition 14. These are proved on paper.
- **The Python scripts check** the finite enumerations over $\mathbb{F}_2$ (Computational results 8a, 8b and 13, the multiset lower bound for Theorem 10, the exact rank $5$ in Proposition 14), finite-field instances of the constructions, independent recomputations, boundary cases, mutations and the `-O` refusal. They do not check the paper proofs.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
