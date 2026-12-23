# Lower bounds for determinantal representations of the hafnian, and for regular representations of undirected Hamiltonian cycle polynomials on 5–7 vertices

Aditya Reddy Pullagurla (decomposition.ai), 21 December 2026. Preprint, not peer reviewed.

## What this archive contains

A determinantal representation of a polynomial F of size m is an m×m matrix of affine linear forms with determinant F; it is regular if its constant part has rank m−1. The paper states the method of M. Hofmann (arXiv:2612.23453v1) for regular representations of every homogeneous polynomial of degree ≥ 4 over every infinite field, including characteristic 2 (the degeneration step for polynomials that are also weighted-homogeneous for distinct weights; the cubic step for degree ≥ 5), and proves:

- every determinantal representation of the hafnian Haf₂ₙ (n ≥ 4) over a field of characteristic ≠ 2 has size at least 9n − 14 (22, 31, 40 for n = 4, 5, 6, above the regular bounds 19, 28, 38 stated in Hofmann's Lean repository CeadeS/perm5; 49 at n = 7 equals his; over subfields of ℝ the Hessian-signature bound 2n² − 5n + 4 in Dugongue's MathProofs repository is larger for n ≥ 6, and over fields of characteristic 0 the full-rank Hessian zero found there gives ⌈n(2n−1)/2⌉, larger for n ≥ 8; the bound 59 below is the largest prime among the denominators and the quantities our proof needs to be nonzero);
- over every field of characteristic 2, where hafnian and Pfaffian coincide, the size is at least 19, 28, 37, 46, 56 for n = 4, …, 8 and 9n − 14 for n ≥ 9 (in characteristic ≠ 2 the same numbers for the Pfaffian are Hofmann's, and we claim nothing new for the Pfaffian there; our only Pfaffian statement beyond his is this one, in characteristic 2);
- over every field of characteristic 0 or greater than 59, every determinantal representation of Haf₁₆ has size at least 61; over ℂ this is one more than ⌈120/2⌉ = 60, the most the Hessian rank method of Mignon and Ressayre gives (over subfields of ℝ the signature bound gives 92);
- over every infinite field, regular representations of the undirected Hamiltonian cycle polynomial on 5, 6, 7 vertices have size at least 9, 11, 13.

The hafnian results hold for all representations because the critical locus of the hafnian and the Pfaffian has codimension at least 6 in every characteristic (Lemma 12), so a proposition of Alper, Bogart and Velasco makes every representation regular.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from `fig1_data.json` (sequences printed by `verify/check.py`). |
| `verify/check.py` | Exact checks of every finite step: weights, the Petersen-matrix identities in ℤ[u₀,…,u₄], Hessian witness minors, the graph enumerations for n = 4, 5, 6 (92, 232, 33 graphs), the bound arithmetic for n ≤ 25, the expansion in the critical-locus lemma, the normal forms and witness ranks for Haf₁₆ (every denominator, and every quantity that must be nonzero, has prime factors ≤ 59), and the case analysis for the Hamiltonian cycle polynomials (1,024 labelled graphs on 5 vertices; 156 and 1,044 isomorphism classes on 6 and 7 vertices); and the substitution that turns UHC_{3N+p} into the directed Hamiltonian cycle polynomial HC_N (N = 3, 4, 5; p = 0, 1, 2), used in the remark on large n. |
| `verify/stress.py` | 15 recomputations by other routes (brute-force matchings, finite differences, brute-force Erdős–Gallai, random points) and 21 mutation tests (altered copies of `check.py` that must fail). |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-21.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3.9 or later (standard library only). Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
```

On an Apple M5 Max (macOS, Python 3, one thread), `check.py` takes 2 s and `stress.py` 23 s. Their last lines, printed only after all assertions hold, are

```
check: all assertions held: framework arithmetic, Petersen lemma, Hessian witnesses, hafnian and Pfaffian bounds (n = 4..25), critical-locus lemma, size-16 hafnian bound, Hamiltonian cycle bounds (n = 5, 6, 7), directed-to-undirected substitution
stress: all assertions held: 15 independent recomputations, 21 mutations rejected
```

## What is not checked by code

The general framework (Theorem 6), the case arguments and Lemma 12 are proved on paper; the programs check every finite computation the proofs use. The framework follows Hofmann's proofs for the permanent, which he formalized in Lean; our version for general polynomials is not formalized.
