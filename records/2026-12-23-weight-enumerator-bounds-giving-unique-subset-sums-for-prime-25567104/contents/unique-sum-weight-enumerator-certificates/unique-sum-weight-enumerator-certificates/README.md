# Weight-enumerator bounds giving unique subset sums for prime-field matrices of large dual distance, with a first-moment method for odd-cycle strong powers (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25567104. Preprint, not peer reviewed.

For a prime p and an invertible matrix M over the field with p elements, the paper bounds the weight enumerator of the code K(M) = {(-M^T v, v)} at 1/(p-1). A value below 2 forces a unique subset sum and hence the non-vanishing of the group-ring element P(M) that Nagy and Pach relate to the Alon–Jaeger–Tarsi conjecture. Theorem 4 gives such a bound for all primes p >= 5 in three ranges of n, under distance hypotheses on the code. Theorem 6 gives seven exact Delsarte–Krawtchouk certificates and checks all 31 classes of [12,6,6] codes over the field with 5 elements. Lemma 2 is a splitting lemma in the group ring that proves the distance bound of Lemma 1. A second part (Theorem 8, Proposition 9, Theorem 10) treats independent sets in strong powers of odd cycles built from linear codes. No new case of the Alon–Jaeger–Tarsi conjecture and no new independent-set bound is claimed. See paper/unique-sum-weight-enumerator-certificates.pdf or the Markdown source beside it.

## Contents

- paper/: the paper (PDF and Markdown source) and the script that draws Figure 1.
- certs/: the four certificate files (JSON, exact integers and reduced fractions as strings).
- verify/check.py: exact verifier, Python 3 standard library.
- verify/check_cpp.cpp: second exact verifier, written separately, C++17 with its own big integers.
- verify/stress.py: independent recomputations, boundary cases and 18 mutation tests.
- PRIOR_WORK_SEARCH_2026-12-23.md: the dated search for prior work.
- logs/: output of the runs below from a fresh unzip of this archive.

## How to verify

From the unpacked directory, with Python 3.8 or later (assertions enabled) and a C++17 compiler:

    shasum -a 256 -c SHA256SUMS
    cd verify
    clang++ -O2 -std=c++17 -Wall -Wextra -Werror check_cpp.cpp -o check_cpp && ./check_cpp ../certs
    python3 check.py
    python3 stress.py

The last lines printed are

    All checks of check_cpp hold.
    All assertions of check.py hold.
    All stress checks hold.

On an Apple M5 Max the three runs take about 6 s, 1 s and 50 s. The programs check every finite claim of the paper in exact arithmetic. They do not check the proofs on paper, nor the completeness of the cited classification of [12,6,6] codes over the field with 5 elements.

The text is licensed CC BY 4.0; the code and data are MIT licensed (see LICENSE). Text and code were produced with substantial help from AI systems. The author directed the work.
