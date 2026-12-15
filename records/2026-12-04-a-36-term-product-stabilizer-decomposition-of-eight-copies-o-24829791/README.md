# A 36-term product stabilizer decomposition of eight copies of the qutrit Norrell state, and γ_N ≤ (1 + log₃ 2)/4

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-04 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829791.svg)](https://doi.org/10.5281/zenodo.24829791)

- **Read:** [qutrit-norrell-stabilizer-rank.pdf](qutrit-norrell-stabilizer-rank.pdf) · [web page](https://decomposition.ai/papers/qutrit-norrell-stabilizer-rank/) · [Zenodo record](https://zenodo.org/records/24829791)
- **Cite:** [doi:10.5281/zenodo.24829791](https://doi.org/10.5281/zenodo.24829791) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** stabilizer rank, qutrit magic states, Norrell state, classical simulation, exact arithmetic, computer-checked identities

## Abstract

For the qutrit Norrell state $|N\rangle=\frac{1}{\sqrt6}(-|0\rangle+2|1\rangle-|2\rangle)$ we write $|N\rangle^{\otimes 8}$ as a linear combination of $36$ tensor products of single-qutrit stabilizer states, and $|N\rangle^{\otimes 10}$ as a combination of $92$. By submultiplicativity the stabilizer-rank exponent satisfies $\gamma_N\le\log_3(36)/8=(1+\log_3 2)/4\approx 0.40773244$. The proof is by hand and the identities are checked entry by entry in exact arithmetic over $\mathbb{Q}(\omega)$ by two separately written programs with no shared code. As a secondary item, an exact finite-field computation gives $\chi(|T_3\rangle^{\otimes 3})\ge 5$ for the qutrit $T$-state; this is weaker than bounds already recorded elsewhere (see Background) and is included only as an independent check. Preprint, not peer reviewed.

**Background.** The previous upper bounds known to us are $\gamma_N\le\log_3(4)/3\approx 0.42061984$ (Labib and Russo, arXiv:2605.28586v1) and $\gamma_N\le\log_3(10)/5\approx 0.41918065$ from a ten-term decomposition of $|N\rangle^{\otimes 5}$ recorded (with a Lean 4 proof) in the Unitary Foundation stabrank repository; the new bound is lower than the latter by $0.01144822$. For $|T_3\rangle^{\otimes 3}$, stabrank records $\chi\ge 7$ at its verified tier and $\chi=8$ at its attested tier (September 2026), so our $\chi\ge 5$ is not new. Related work: Bravyi, Smith and Smolin (doi:10.1103/PhysRevX.6.021043); Qassim, Pashayan and Gosset (doi:10.22331/q-2021-12-20-606); Kocia and Sarovar (doi:10.1103/PhysRevA.103.022603); Bevins (arXiv:2610.17500); Liu and Zhou (arXiv:2612.02236). We searched arXiv, the works citing arXiv:2605.28586 (Semantic Scholar; the OpenAlex query was rate-limited that day), Zenodo, the stabrank site, bound files and pull requests, and the web on 4 December 2026, and found no decomposition of $|N\rangle^{\otimes m}$ giving an exponent below $\log_3(10)/5$; this is not a claim of priority.

**Method.** Three rescaled single-qutrit stabilizer states satisfy $|\tilde p_k\rangle=|N_0\rangle+\omega^k|+_0\rangle$ over $\mathbb{Z}[\omega]$. Averaging tensor products of these over $\mathbb{F}_3$-phases cancels every mixed term whose number of $|+_0\rangle$ blocks is not divisible by $3$; the few surviving cross terms are removed with a handful of extra product states. This gives $36$ terms for eight copies and $92$ for ten copies. The lower-bound computation reduces modulo primes $p$ with $18\mid p-1$ and $(3/p)=1$; a Hadamard bound on stabilizer minors shows that an $\mathbb{F}_p$-search over all quadruples of three-qutrit stabilizer states (reduced by a symmetry group of order $324$) is exhaustive. The phase averaging is related to the linear-code approach suggested by Qassim, Pashayan and Gosset; what is new is the specific $36$- and $92$-term decompositions and the exponent. The stabrank repository writes the Norrell state as $(|0\rangle+|1\rangle-2|2\rangle)/\sqrt6=-X|N\rangle$, which has the same ranks. The stabrank repository uses the same kind of reduction modulo a prime under a Hadamard bound.

**Verification.** `python3 verify/verify_norrell_exact.py` (Python standard library, exact $\mathbb{Q}(\omega)$; 40.0 s) and the separately written `python3 verify/cleanroom/v2_cleanroom_upper.py` (72.4 s) check every amplitude of the $m=4,5,8,10$ decompositions and the stabilizer property of every factor, and reject 4 and 6 corrupted witnesses. The C++20 programs `verify/verify_lower_bounds_exact.cpp` (primes $1000000009$, $1000000297$, $2000000089$: 58.4 s, 43.9 s and 42.5 s wall time) and `verify/cleanroom/v2_cleanroom_lower.cpp` (primes $1000000513$, $2000000089$: 68.4 s and 74.1 s) (no shared code, but the same symmetry reduction) report no rank-$\le 4$ decomposition of $|T_0\rangle^{\otimes 3}$ and find planted positive controls. Runs from a fresh unzip on an Apple M5 Max, 16 threads for C++. Not checked by code: submultiplicativity, the reduction lemma modulo $p$, the completeness count of stabilizer states, and the symmetry argument; these are proved in the paper.

**Scope and limits.** Theorem 1 is an upper bound; $\chi(|N\rangle^{\otimes 8})$ is not known. The stabrank entries are not peer reviewed and are reported at the tier the repository gives them. For the cited papers we read abstracts and bibliographic records, not full texts, and cite no theorem numbers. Proofs are not formalized and have not had outside review. All code was written for this work; there is no third-party code.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [qutrit-norrell-stabilizer-rank.pdf](qutrit-norrell-stabilizer-rank.pdf) | 85,303 | `df2710a2d07aeb2bacf8dedc9df89764` |
| [qutrit-norrell-stabilizer-rank-v1.zip](qutrit-norrell-stabilizer-rank-v1.zip) | 154,103 | `8cc4590c4ccc88f3962c2eb3e59f01de` |

## How to cite

```bibtex
@misc{pullagurla_qutrit_norrell_stabilizer_rank,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A 36-term product stabilizer decomposition of eight copies of the qutrit Norrell state, and γ_N ≤ (1 + log₃ 2)/4},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829791},
  url          = {https://doi.org/10.5281/zenodo.24829791}
}
```
