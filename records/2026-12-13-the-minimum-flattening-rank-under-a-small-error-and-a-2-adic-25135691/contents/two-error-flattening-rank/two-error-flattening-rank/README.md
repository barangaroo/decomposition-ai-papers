# The minimum flattening rank under a small error and a 2-adically divisible error

Aditya Reddy Pullagurla (decomposition.ai), 13 December 2026. doi:10.5281/zenodo.25135691. Preprint, not peer reviewed.

## What this archive contains

The paper determines the least rank of $Z$ in $I_n=Z+G+E$ with $2^bZ$ integral, $G\in2^q\mathbb Z^{n\times n}$ and $\|E\|_F\le\epsilon\sqrt n$. The value is exactly $\lceil nq/(b+q)\rceil$ in an explicit window of errors, and its limit is $(1-\epsilon^2)/(1+\lambda)$ as $n,q\to\infty$ with $b/q\to\lambda$. The same holds for one cut of a product of shared indices. The paper also classifies when a single approximation attains the unrounded value $\rho n_A$, $\rho=q/(b+q)$, on several cuts at once: for a prime denominator, exactly when some label common to all the cuts has size divisible by the denominator. The proofs are on paper. The programs check the constructions and one exhaustive finite case.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and PDF. |
| `verify/check.py` | One-cut witnesses (1872 small cases, three larger ones). |
| `verify/simultaneous.py` | Single-cut and cyclic tensor witnesses, the frontier point $(3,3,3)$. |
| `verify/products.py` | Witnesses for composite denominators, including the six block matrices for $p=9,10$. |
| `verify/stress.py` | Exhaustive binary residue search, Gram-rank rechecks, counterexamples, 19 corrupted inputs. |
| `verify/binary_minors.cpp` | Independent exhaustive search over all 70,554,353 small integer arrays. |
| `logs/` | Logs of the runs below from a fresh unzip of this archive. |
| `PRIOR_WORK_SWEEP_2026-12-13.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`), standard library only; a C++17 compiler.

```bash
cd verify
python3 check.py
python3 simultaneous.py
python3 products.py
python3 stress.py
c++ -std=c++17 -O3 binary_minors.cpp -o minors && ./minors
```

Expected last lines:

```
(17, 18, 84) rank 14 relative error squared 16781319/584115552256
n=4, b=q=18: (3, 3, 3) relative squared error 151031811/274877906944
100 product cuts checked
Binary residuals: {(): 21673, (1,): 8, (2,): 8, (4,): 8} rank-one threshold squared: 1/2
70554353 arrays, minimum cost passing all three cuts 64, only the two single-entry residues
```

Runtime: under one second per command on an Apple M5 Max (single thread); see `logs/`.

## What the programs do and do not check

All arithmetic is exact (integers and rationals). Every success line follows an assertion, and the Python scripts refuse to run under `python3 -O`. The programs check the upper-bound constructions, the finite searches of Section 3.9 of the paper and the properties of the six block matrices used for $p\in\{9,10\}$. They do not check the lower-bound proofs, which are on paper. Nothing is formalized in a proof assistant. Machine paths in `logs/` are replaced by `<...>`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
