# Limits of finite exact tensor fitting by alternating least squares: fixed full-rank starts, and three or four updates at width 2r−1

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25596808. Preprint, not peer reviewed.

## What this archive contains

Alternating least squares (ALS) fits k rank-one terms to a tensor by replacing one whole factor matrix at a time with a least-squares minimizer. For tensors whose rank-r factors are arbitrary matrices plus Gaussian perturbations, the paper proves four limits of finite exact fitting (probability one over the perturbation):

- **Theorem 1.** For order d ≥ 3, mode sizes at least k + r and every fixed starting tuple of full column rank: if k < r^(d−1) no finite sequence of whole-mode updates fits exactly; if k ≥ r^(d−1) the update that first completes a visit to every mode fits exactly. Tan and Wang (doi:10.5281/zenodo.23585315) proved this threshold for almost every joint choice of target and start.
- **Theorem 2.** At width 2r−1 with r ≥ 3, three whole-mode updates cannot fit exactly if the first minimizer is chosen from its own least-squares objective (constant term included), the starting factors and independent randomness only.
- **Theorem 3.** At width 2r−1 with r ≥ 37, four updates cannot fit exactly when the mode left unchanged by the first two updates starts with a column span of dimension at most two, and the first two updates read only least-squares objectives.
- **Theorem 4.** At width 2r−1 with r ≥ 131072 and n ≥ 3r−1, four updates cannot fit exactly from any input-independent start when the first two updates read only least-squares objectives and the third is a least-squares minimizer.

Computations may use field operations, comparisons and real root extractions. None of the statements concerns approximate fitting.

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper. Figure 1 is TikZ code inside the LaTeX file. |
| `verify/exact.py` | Exact rational linear algebra shared by the checks. |
| `verify/check_fixed_start.py` | Theorem 1: exact ALS runs from fixed full-rank starts at and below r^(d−1) (rational and modulo 2^61−1), dense normal equations, formula (3.1), the Fourier witness of Lemma 6. |
| `verify/check_structure.py` | Lemmas 7–10: exact length-(2r−1) decompositions of the diagonal tensor for r = 3..7, reciprocal rank two, kernel identity, one-row rigidity, the bilinear-observation bound. |
| `verify/check_bounds.py` | Lemmas 19, 23 and 25 on random and adversarial instances; every numerical endpoint of Theorems 2–4. |
| `verify/stress.py` | Second implementation of the exact update, boundary cases and 10 mutated statements that must be rejected. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 with SymPy. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_fixed_start.py
python3 check_structure.py
python3 check_bounds.py
python3 stress.py
```

On the development machine these take about 11, 1.5, 4 and 2 seconds. Their last lines, printed only after all assertions hold, are

```
Theorem 1 checks passed: 168 words at and below r^(d-1), 48 Fourier witness cases
Lemmas 7-10 checks passed: 5 decompositions, 5 rigidity systems, 149 bilinear maps
bounds checks passed: 108 constraint, 161 span, 142 pairing instances; all endpoints
stress: 10 mutations rejected, second implementation agrees on 8 updates, boundary cases pass
```

## What is not checked by code

All theorems are proved in the paper. The programs check finitely many instances of the identities, ranks and inequalities that the proofs use; they do not check the proofs themselves.
