# A real tensor whose border rank stays unchanged after adding a rank-one summand

Aditya Reddy Pullagurla · decomposition.ai · 14 December 2026 · DOI 10.5281/zenodo.25573114

Preprint, not peer reviewed. Paper proofs, with two auxiliary exact checks.

## Result

For any 21 distinct positive real numbers the paper gives a tensor of format 20 × 9 × 9. Both over the reals and over the complex numbers its rank and border rank are 21 and adjoining a scalar leaves the border rank at 21. Integer parameters give integer entries. A sum of k members on disjoint spaces has rank 21k and border rank 20k + 1 for every positive k. Two choices of nodes give equivalent tensors exactly when the sets differ by a common positive factor.

## Replay

Run in the unpacked directory with Python 3.8 or later, standard library only, assertions enabled.

    python3 verify/check.py
    python3 verify/stress.py

Expected output

    Checked 2100 entries, 283 nonzero, and both coefficient identities.
    The 315 minor equations have rank 150 over F_101 and F_1009.
    Lagrange sums agree. Exterior rank 150. Checked 42 deletions in two fields.
    Rejected 15 corruptions and checked boundaries and optimized refusal.

Each program took about a second or less on an Apple M5 Max. See the individual timings in `logs/`. The integer example uses the nodes 1 through 21. To obtain its 20 ordered slices, without the scalar, use

    python3 -B -c 'from verify.check import concrete; print(concrete())'

The slice order is increasing from 0 through 20, omitting 6. The final two axes are the rows and columns. Formula (4) gives every entry in the old block.

## What is checked

The first program computes remainders over the integers, checks the interpolation identity and two coefficient identities, and expands the quadratic minor equations over the fields of orders 101 and 1009. The second program independently builds Lagrange polynomials, checks the real example by exact integer sums with a common denominator, obtains the same minor rank by exterior products, computes the two multiplication ranks for all deletions in those fields and tests corrupted inputs and optimized execution. The negative tests include the case of a zero node. The programs do not check the general proofs. No Lean proof is claimed here.

`logs/checksums.log` records the check of the build used to make the logs. To check the final archive, run `shasum -a 256 -c SHA256SUMS` in the unpacked directory.

The archive contains paper source and PDF, the script and TikZ source of Figure 1 (running paper/figures/make_fig1.py regenerates fig1.tex and asserts the counts it shows), both programs, replay logs, a dated literature comparison, the license and a SHA256 manifest. The code is MIT licensed and the text is CC BY 4.0. The author directed the work with substantial AI assistance, including OpenAI Codex. See the disclosure and limitations in the paper.
