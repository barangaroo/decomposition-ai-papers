# All 6×6 standardized Laplacians with eigenvalue (1+2i/√3)/6, a boundary point of their eigenvalue region (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 27 December 2026 · doi:10.5281/zenodo.25679590. Preprint, not peer reviewed.

A standardized Laplacian of order n is a real n×n matrix with zero row sums and off-diagonal entries in [-1/n, 0].
With z = 1 + 2i/√3, the paper proves that every standardized Laplacian of order six with eigenvalue z/6 is, after a
simultaneous permutation of rows and columns, a member of the two-parameter family of P. Chebotarev and H. Manjunath
(arXiv:2612.39068v1, Section 11), and that z/6 lies on the boundary of the eigenvalue region of order six.
The proof is on paper except for one step (no eigenvector hull with five vertices), which rests on the integer
certificate `verify/certificate.json`.

## Contents

- `paper/`: the paper (PDF and Markdown source) and the script that draws Figure 1 (needs numpy and matplotlib; not needed for verification).
- `verify/`: the certificate and the programs. Python 3.10 or later, standard library only.
- `search/`: the program that found the certificate (needs numpy, scipy and clarabel; not needed for verification).
- `logs/`: output of the programs, run from a fresh copy of this archive.
- `PRIOR_WORK_SWEEP_2026-12-27.md`: the literature search.
- `SHA256SUMS`: checksums (`shasum -a 256 -c SHA256SUMS`).

## How to verify

Run in `verify/`. Total time: under ten seconds on an Apple Silicon Mac (single thread each; exact wall times are in `logs/`).

| Command | Last line of output |
|---|---|
| `python3 check_real.py` | `REAL OK: leaves per order type (no ear, one ear, two adjacent ears) = 1, 1, 26; 336 leading minors of 12x12 integer matrices, all positive` |
| `python3 check_hermitian.py` | `HERMITIAN OK: (leaves, six-way splits) per order type = (1, 0), (1, 0), (26, 5); 168 leading minors in Z[sqrt(-3)], all real and positive; scaled Fourier values 12p_k/sqrt3 = (0,0,0,0,24,24)` |
| `python3 stress.py` | `STRESS OK: both programs give the same form at all 28 leaves (2744 evaluations at 638 distinct vectors), rational LDL positive; 12000 generic and 150 tied placements match the sign rules; origin estimate on 1694 pentagons; covering on 20000 pairs; 15 exact family members, 45 perturbations rejected; 9 corruptions each rejected by both programs (18 rejections); 3 -O refusals` |

`check_real.py` and `check_hermitian.py` each check the certificate completely and independently (Lemma 6 of the paper):
real 12×12 matrices with fraction-free elimination, and Hermitian 6×6 matrices over Z[√-3] with the permutation
expansion. `stress.py` compares the two, tests the geometric lemmas and the family on finite cases, rejects nine corruptions of the
certificate or the sign tables in each checker (18 rejections) and checks that every program refuses `python3 -O`. `python3 check_real.py --mutate` and
`python3 check_hermitian.py --mutate` run a corrupted certificate and must fail.

## Licence

Text and figures: CC BY 4.0. Code: MIT (see `LICENSE`).

Text, proofs and code were produced with substantial help from AI systems; the author directed the work.
