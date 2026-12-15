# Spectral sets in $\mathbb{F}_p^3$ near $p^2$ elements (with a second part on $\mathbb{F}_{13}^3$)

Archive for the preprint "No spectral subset of $\mathbb{F}_p^3$ has $(p - r)p$ elements when $r \ge 1$ and $2r^3 \le p^2$ ($p \ge 7$)", Aditya Reddy Pullagurla (Independent researcher, Sydney, Australia; ORCID 0009-0005-2870-4637), 5 December 2026, doi:10.5281/zenodo.24829811. Preprint, not peer reviewed.

## What is claimed

First part (hand proofs; the programs check identities, examples and a table):

- Theorem 2: for every prime $p \ge 7$, no $A \subset \mathbb{F}_p^3$ with $p^2 - 2^{-1/3}p^{5/3} \le |A| < p^2$ is spectral (equivalently, none of size $(p - r)p$ with $r \ge 1$, $2r^3 \le p^2$).
- Theorem 3: for every prime $p \ge 5$, no $A \subset \mathbb{F}_p^3$ of size $(p - r)p$ with $r^2 + 7r\sqrt{p} \le p^{3/2}$ is spectral; in particular none with $p^2 - p^{7/4} + \frac{7}{2}p^{3/2} \le |A| < p^2$. Uses Weil's bound.
- Earlier results for all primes: Malikiosis (arXiv:2212.13592v1, Theorem 1.4): $p^2 - p\sqrt{p} + \sqrt{p} < |A| < p^2$; and the stronger range sketched in Section 6, equation (6.1), of the same paper for sets not in parallel planes, $r < 3(p-1)/(\sqrt{3p-5}+1)$. Our criterion matches (6.1) for $11 \le p \le 43$, is weaker at $p = 5, 7$ and stronger for every tested prime $p \ge 47$ (`verify/compare_sketched_bound.py`).

Second part ($p = 13$):

- Theorem 6 (computer-assisted, partly resting on a single implementation; see Limits): no 26-element subset of $\mathbb{F}_{13}^3$ is spectral.
- Proposition 7 (hand proof, all primes $p \ge 5$): in a spectral pair of size $2p$ in $\mathbb{F}_p^3$, no member lies in two parallel planes or has $p$ points in a plane.
- Theorem 8 (hand proof, conditional on vanishing mixed moments through degree $p - 3$): part (1) rules out size $p(p - 1)/2$ for $p = 7$ and all primes $p \ge 13$ under that hypothesis; part (2), for size $p(p + 1)/2$, generalises the pair count of Ferguson–Iosevich, Lemma 13.5 ($p = 11$).
- Theorem 9 (computer-assisted): a spectral 39-element subset of $\mathbb{F}_{13}^3$ not contained in three parallel planes has at most 8 uniform normals on each projective line.
- Corollary 10: a spectral subset of $\mathbb{F}_{13}^3$ that does not tile has 39, 52, 65, 78 or 91 elements.

## Contents

| Path | What it is |
|---|---|
| `paper/fuglede-fp3-nonspectral.{md,pdf}` | the paper (PDF built with `pandoc --pdf-engine=tectonic`) |
| `verify/verify_all.py` | first part: exact integer/rational checks of the identities, finite-field examples of Lemmas 2–4, Lemma 5 for small $p$, six altered statements; writes `data/exclusion_table.json` |
| `verify/independent_check.py` | first part, separately written: identities in an exact polynomial ring, Lemma 6(1) in 50-digit interval arithmetic, Lemmas 1–4 on spectral pairs, Weil's bound on examples (floating point, sanity check only), all 171 table rows against the data file and the paper, eight altered statements |
| `data/exclusion_table.json` | largest excluded $r = p - k$ for each method and each of the 171 primes |
| `verify/f13/verify_f13.py`, `verify/f13/verify_radon_f13.c` | second part: exhaustive searches for Lemmas 9 and 10 and Theorem 9 (Python and C11, integer arithmetic only), Theorem 8 identities for 167 primes, ten control checks; writes `verify/f13/summary.json` |
| `verify/f13/sat_check_f13.py` | second part, separately written from the statements only: orbits recomputed, Lemma 9 encoded as SAT problems (PySAT / CaDiCaL), existence in Lemma 10(2), a regression example showing why Lemma 10(3)–(5) need an exact uniform set, Theorem 8 identities |
| `verify/f13/column_check_f13.py`, `verify/f13/column_search_f13.c` | second part, separately written from the statements only: direct column-by-column search for the line-sum functions of Lemma 10(1)–(2) (no polynomial profiles), one uniform set from each orbit of 9-sets and 8-sets; structure of all solutions in Lemma 10(2) checked. Long run: only with `RUN_LONG=1` |
| `verify/compare_sketched_bound.py` | first part: exact comparison of Theorem 1 and Theorem 2 with the sketched bound (6.1) of arXiv:2212.13592v1 for the 171 primes; asserts the statements and the small table in the paper |
| `reproduce.sh` | runs all programs; fails if the regenerated table differs from the shipped one or any assertion fails |
| `logs/` | output of a run from a fresh unzip of this archive |

## How to verify

```
bash reproduce.sh
```

Needs Python 3.9+ and `clang`; the SAT check additionally needs `pip install python-sat` (it is skipped, with a message, if that package is missing). The direct search `column_check_f13.py` is long and runs only with `RUN_LONG=1 bash reproduce.sh`; the log of our run is in `logs/column_check_f13.log`. Expected last line: `reproduce.sh: all checks finished with exit status 0.`

## Limits

- The general-prime proofs are not machine-checked and have not been reviewed by specialists.
- Weil's bound, Blokhuis's blocking-set bound and the journal version of Malikiosis's paper were not read in the original; see the paper's Scope section.
- For $p \le 11$ Fuglede's conjecture in $\mathbb{F}_p^3$ is already proved (Aten et al.; Birklbauer; Fallon–Mayeli–Villano; Ferguson–Iosevich); the small-prime exclusions there are a different proof of known cases.
- `verify_all.py` alone does not detect every change to the table values; the byte comparison in `reproduce.sh` and `independent_check.py` do.
- Theorems 6 and 9 rest on the finite statements of Lemmas 9 and 10 and on the census in the proof of Theorem 9. Lemma 9 and Lemma 10(1)–(2) are checked by two programs with different methods (profile search in `verify_f13.py`/`verify_radon_f13.c`; SAT check for Lemma 9; direct column search for Lemma 10(1)–(2)). Lemma 10(3)–(5) are checked by the C profile search only, and the Theorem 9 census by the C and Python parts of the profile search (same method); the direct column search did not finish on those cases within an hour each. The SAT solver produces no proof certificates.
- Theorem 8 is conditional; in $\mathbb{F}_{13}^3$ the sizes 39, 52, 65, 78, 91 remain open.
