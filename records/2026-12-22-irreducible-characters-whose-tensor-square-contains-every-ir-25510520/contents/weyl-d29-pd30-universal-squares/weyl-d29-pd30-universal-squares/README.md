# Irreducible characters whose tensor square contains every irreducible character, for the Weyl group D₂₉ and for D₃₀/{±I} (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-22. DOI: 10.5281/zenodo.25510520. Preprint, not peer reviewed.

## What this archive contains

An irreducible character ψ of a finite group G is called universal if ψ² contains every irreducible character of G. D_n is the Weyl group of type D_n (the even-sign subgroup of B_n = C₂ ≀ S_n) and PD₃₀ = D₃₀/{±I}. The paper shows:

- Theorem 1: the restrictions to D₂₉ of χ^((6,3,2,1,1,1),(6,3,3,1,1,1)) and χ^((5,4,2,2,1),(5,4,3,2,1)) are universal for D₂₉.
- Corollary 2: with Theorem 4 of the earlier paper (doi:10.5281/zenodo.25162507), these are the only two universal characters of D₂₉.
- Theorem 3: the restrictions to D₃₀ of χ^((5,4,2,2,1),(6,4,2,2,1,1)), χ^((5,4,2,2,1),(5,5,2,2,2)) and χ^((6,3,2,1,1,1),(6,4,2,2,1,1)) are trivial on −I and universal for PD₃₀.

Each statement reduces (Lemmas 4 and 5, proofs on paper using Proposition 10 of the earlier paper) to the positivity of exact multiplicities in B₂₉ or B₃₀: 219,595 for each D₂₉ pair, which equal the multiplicities in D₂₉, and 151,753 for each PD₃₀ pair, which are lower bounds for the multiplicities in PD₃₀. Whether D₂ₘ₊₁ (m ≥ 14) and PD₄ₖ₊₂ (k ≥ 7) have universal characters in general remains open.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from the witness partitions. |
| `verify/ref_classsum.cpp` | Exact computation of every multiplicity with GMP big integers (class-sum form, Lemma 4). Written from scratch, independently of the author's programs, by an AI model (not a human). |
| `verify/check.py` | Compiles and runs `ref_classsum.cpp` on the five pairs; asserts the target sets, counts, positivity, and equality with the value files. |
| `verify/values/` | All exact multiplicities (`*.val.gz`, one line `VAL j gamma \| delta = M` per target) and `values.sha256` (SHA-256 of the uncompressed files). |
| `verify/formula1_sample.py`, `verify/lr_route.py` | Second route on 209 sampled witness–target comparisons (127 distinct targets), compared with the shipped values that `check.py` recomputes: equation (1) of the earlier paper with Littlewood–Richardson coefficients from tableaux (written by the same AI model). |
| `verify/brute_bn.py`, `verify/test_lr.py` | Brute force over the groups B₄, B₅, B₆, and a check of the tableau enumeration (same AI model); run by `stress.py`, which also checks a degree identity over all D₂₉ values. |
| `verify/stress.py` | Independent recomputation in small cases, boundary cases, 21 mutation tests, the `python3 -O` refusal, and a check that the author's C++ program in `verify/author_programs/` exits with an error on a failing case and on an unknown case (this compiles that program, which needs a compiler with `__int128_t`, such as clang or gcc). |
| `verify/author_programs/` | The author's earlier programs (C++ modulo two primes; exact Python, which needs `verify/verify.py` of the earlier archive) with their logs. They share one algorithm and are not replayed here. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-20.md` | Dated search for earlier work, with the hits read. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs a C++17 compiler (with `__int128_t` support for the stress file), GMP (with `gmpxx`; set `CXX` and `GMP_PREFIX` if they are not found in `/opt/homebrew` or `/usr/local`) and Python 3 (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 formula1_sample.py
python3 stress.py
```

On an Apple M5 Max laptop (18 CPU cores, arm64), `check.py` takes about three to eight minutes, `formula1_sample.py` two to five minutes and `stress.py` under three minutes. They print, only after their assertions pass,

```
check passed: D29a, D29b, PD30a, PD30b, PD30c
formula (1) sample passed: 209 comparisons, 127 targets, 0 mismatches
stress passed: brute force B4-B6, LR <= 9, boundary cases, 21 mutations, -O refused
```

## What is and is not checked

The programs check finitely many multiplicities exactly, the class-sum formula against the group itself for B₄, B₅, B₆, and equation (1) on a sample. They do not check Proposition 10 or Theorem 4 of the earlier paper in general, or the reductions (Lemmas 4 and 5), which are proofs on paper. The paper and proofs were checked by AI-model reviewers, not by a human expert.
