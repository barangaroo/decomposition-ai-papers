# Class-group obstructions to integral equivalence of bilinear schemes over rings of integers, and integral bilinear rank of non-commutative orders (computer-assisted)

Preprint, not peer reviewed.
Author: Aditya Reddy Pullagurla (decomposition.ai). Date: 2026-12-06. Licence: CC BY 4.0 (see `LICENSE`).

## Contents

- `paper/paper.md`, `paper/alg4-class-group-rank.pdf`: the manuscript (Theorems 1-4, proofs, dated prior-work check, verification, scope and limits, references).
- `run_all.sh`: reruns every verifier (below).
- `verify/verifier_v1_py.py`: verifier V1, Python standard library only (`int`, `fractions.Fraction`).
- `verify/verifier_v2_cpp.cpp`: verifier V2, standalone C++17 with its own big-integer and big-rational arithmetic; shares no code with V1.
- `data/alg4_certificates.json`: certificate bundle (integers and rationals as integer pairs; no floats).
- `data/source_schemes.json`: the 26 rational group-algebra schemes of Theorem 2B and the Wedderburn data used to read them, extracted from an earlier computation of the author (keys `d4_wedderburn`, `q8_wedderburn`, `d4_rational_schemes`, `q8_rational_schemes`; other keys of the original file are omitted).
- `data/seed_*.txt`, `data/best_*.txt`: starting points and best upper-bound witnesses of the flip-graph search for the group rings.
- `lean/`: Core Lean 4 module `Alg4Lean.lean` (no Mathlib), `audit_axioms.lean`, `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.36.0`).
- `tools/generate_certs.py`, `tools/flip_search.cpp`: the programs that produced the certificate and the witnesses. They are included for provenance and are not run by `run_all.sh`. `generate_certs.py` needs `scipy` and `python-sat`.
- `logs/run_all.log`: output of `bash run_all.sh` on the files in this archive.
- `REFEREE.md`, `REFEREE_ROUND2.md`: independent referee reports (AI referee; round 1 and round 2). `SELF_CHECK.md`: record of the changes made and of the release checks.

## Main results (details and exact statements in the paper)

1. **Theorem 1 (1A-1C).** Local-to-global criterion over $\mathcal{O}_K$ for integral De Groote equivalence of a right-surjective bilinear scheme: local integrality is a finite integer linear program at each bad prime; global integrality is equivalent to trivial Steinitz and scalar classes in $\mathrm{Cl}(\mathcal{O}_K)$ for some local-to-global solution. For every $K$ with $h_K>1$ and $m\ge 2$ there are $\langle m,m,m\rangle$ schemes locally integral everywhere with no global $\mathcal{O}_K$-integral equivalent (scalar obstruction); if $\gcd(m,h_K)>1$ also with trivial scalars (Steinitz obstruction). Witnesses for $m=2$, $K=\mathbb{Q}(\sqrt{-5})$: ranks 14 and 20.
2. **Theorem 2 (2A-2B).** Criterion for $\mathcal{H}[T^{-1}]$-integrality of rational quaternion schemes (Hurwitz order), and a census of 26 rational group-algebra schemes: 13/13 $\mathbb{Q}[D_4]$ cores clear to $M_2(\mathbb{Z})$; the 13 $\mathbb{Q}[Q_8]$ cores give six distinct minimal localization sets.
3. **Theorem 3.** $R_{\mathbb{Z}}(\mathcal{L})=R_{\mathbb{Z}}(\mathcal{H})=8$; $R_{\mathbb{F}_2}(\Gamma_0(2)/2\Gamma_0(2))=6<7=R_{\mathbb{Z}}(\Gamma_0(2))$; $R_{\mathbb{Z}}(\mathcal{D})=8>7=R_{\mathbb{Z}}(M_2(\mathbb{Z}))$.
4. **Theorem 4 and Corollary 4.1.** $R_{\mathbb{F}_2}(\mathbb{F}_2[D_4]/J^3)=10<11=R_{\mathbb{F}_2}(\mathbb{F}_2[Q_8]/J^3)$; $16\le R_{\mathbb{Z}}(\mathbb{Z}[D_4])\le 25$, $17\le R_{\mathbb{Z}}(\mathbb{Z}[Q_8])\le 25$. The radical-substitution step is the classical lemma of Alder-Strassen (Lemma 5.1, cited).

Related record by the same author: https://doi.org/10.5281/zenodo.24829787 (rational-coefficient criterion; its lattice-stabilization step is re-proved as Lemma 2.1).

## How to verify

Requirements: `python3`, `clang++` (C++17), and Lean 4 `v4.36.0` through `elan` (`lake` on `PATH` or in `~/.elan/bin`). Set `SKIP_LEAN=1` to skip the Lean step.

```bash
bash run_all.sh
```

Expected: four numbered steps, each ending without an assertion failure; the last line is `=== all verification steps in run_all.sh completed with exit status 0 ===`. Archived run (`logs/run_all.log`; Apple M5 Max, macOS arm64, Python 3.9.6, Apple clang 21.0.0, Lean 4 v4.36.0 / Lake 5.0.0): V1 `3.09s`, V2 `1105 ms`, whole script about 9 s wall including the Lean build. Both verifiers print `12/12` rejected mutations; the Lean audit prints `ALL 7/7 THEOREMS CLEAN`.

What is checked: certificates and concrete instances for Theorems 1B-1C (ideal and order generation, tensor identities), 2B (trilinear identity and Farkas certificates for each of 26 schemes, spurious-prime checks), 3 (rank witnesses and an exhaustive $\mathbb{F}_2$ search), 4 (direct reconstruction of $\mathbb{F}_2[G]/J^3$, exhaustive lower bounds $10$ and $11$, upper-bound witnesses), plus Lean statements for the non-principality of $\mathfrak{p}_2$, the Bezout identity over $\mathbb{Z}[i,\tfrac{1+\sqrt5}{2}]$ and four rank witnesses. What is not checked: the general proofs (Lemma 2.1, Theorems 1A-1C and 2A, Lemma 5.1) are on paper only; the 26 input schemes are checked as exact identities but their discovery is not reproduced.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
