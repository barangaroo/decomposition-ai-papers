# Infinite average condition number of tensor rank decomposition for binary tensors and three-way tensors with a side at most three (partial results)

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25571839. Preprint, not peer reviewed.

Beltrán, Breiding and Vannieuwenhoven conjectured that the expected condition number of the tensor rank decomposition problem is infinite for Gaussian identifiable tensors of every rank r ≥ 2 in every generically identifiable format (arXiv:1903.05527v2, Conjecture 1.8). This record shows, under the identifiability hypothesis on the format itself, that the expected condition number is infinite in three families of formats: every format with a side of length at least r (Theorem 2), every binary format 2 × ⋯ × 2 (Theorem 3), and every three-way format with a side of length two or three (Theorem 4). The common tool is Theorem 1: the mean is infinite when the join of the tangential variety of the Segre variety with r − 2 copies of the Segre variety has dimension one less than the expected dimension of the r-th secant variety. Theorem 1 can also give the conclusion for a single format and rank through one exact rank computation; this gives an infinite mean for 4 × 4 × 4 tensors of rank five and 5 × 5 × 5 tensors of rank six (Computational result 15). We know of no generically identifiable format and rank where the dimension statement fails, but the conjecture for all formats, and the infinite families beyond those above (for example all cubic formats n × n × n), remain open. See paper/tensor-decomposition-infinite-mean-condition.pdf or the Markdown source beside it.

The proofs are in the paper. Three finite parts are computer-assisted: binary orders 3 to 12 (Computational result 8), 34 three-way formats (Computational result 14) and 4 × 4 × 4 at rank five and 5 × 5 × 5 at rank six (Computational result 15).

## How to verify

From the unpacked directory run the following. Use Python 3.9 or later with assertions enabled (checked with Python 3.9.6 and 3.15.3). The programs use only the standard library.

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 binary_primal.py
    python3 binary_dual.py
    python3 three_primal.py
    python3 three_dual.py
    python3 cube_exact.py
    python3 cube_dual.py
    python3 arithmetic.py
    python3 stress.py

The last lines of output are

    binary boundary ranks r(d+1)-1 attained for d = 3..12 (rank over F_3)
    binary boundary ranks r(d+1)-1 attained for d = 3..12 (rank modulo 101)
    34 formats: boundary rank r(q+n+1)-1 attained (rank modulo 101)
    34 formats: annihilator dimension 3qn - r(q+n+1) + 1 (modulo 127)
    boundary dimension D-1 attained for 4x4x4 at rank 5 and 5x5x5 at rank 6 (exact over Q)
    annihilator dimension n^3-(D-1) for 4x4x4 at rank 5 and 5x5x5 at rank 6 (modulo 101 and 127)
    arithmetic of the proofs replayed on the stated ranges
    stress tests completed

On an Apple M5 Max with Python 3.15.3 and one process the eight runs took about 4, 45, 10, 7, 1, 1, 1 and 1 seconds. The logs in logs/ give the full output and times of a run from a fresh extraction of this archive; logs/checksums.log is the checksum transcript of that extraction. SHA256SUMS covers every other file.

## What the programs check

binary_primal.py and binary_dual.py compute, by different code and modulo the primes 3 and 101, the rank of the vectors spanning the space W of the paper for the binary witnesses in verify/binary_witnesses.txt. three_primal.py and three_dual.py do the same for the 34 three-way witnesses, the second through the annihilating trilinear forms, modulo 101 and 127. A full rank modulo a prime gives a nonzero integer minor. cube_exact.py and cube_dual.py do the same for 4 × 4 × 4 at rank five and 5 × 5 × 5 at rank six, exactly over the rationals and through the annihilator modulo 101 and 127. arithmetic.py replays, on finite ranges, the integer inequalities and the case split used in the proofs. stress.py tests the encodings, rejects corrupted witnesses in both implementations, recomputes instances of Theorem 2 with a third eliminator, and checks that every program refuses to run under python3 -O. The programs do not check the proofs of Theorems 1 to 4, which are on paper and were checked by AI referees, not by peer review.

PRIOR_WORK_SEARCH_LOG_2026-12-23.md records the literature search.

The text is licensed CC BY 4.0 and the code MIT (see LICENSE). Text and code were produced with substantial help from AI systems. The author directed the work.
