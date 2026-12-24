# Waring-rank savings for two cubic forms can grow quadratically in the smaller number of essential variables, conditional on an unrefereed preprint

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI 10.5281/zenodo.25555704 (reserved at upload). Preprint, not peer reviewed.

Assuming the Euclidean tensor price of an OpenAI preprint of 24 November 2026, with explicit rates for direct sums of three-tensors in characteristic zero.

All theorems are conditional: they assume the Euclidean tensor price of an OpenAI preprint of 24 November 2026 (its Theorem 1.1 and sum bound (2.3)), which has not been peer reviewed; Section 1 of the paper lists every unrefereed input and where it is used.

Theorem 4 of the paper: for every sufficiently large d there are two integer cubic forms in disjoint variables, the first with exactly d essential variables and the second with more, whose Waring ranks (sums of weighted cubes of linear forms) save at least d^2/1400 when the forms are added. This holds over the reals, the complex numbers and every field of characteristic zero. Theorem 5 gives a saving r - O(r^(21/22)) at prescribed smaller Waring rank or excess r. Theorems 1 and 3 give explicit rates for the ordinary rank of direct sums of three-tensors, from a construction of Jin Xie (MathOverflow answer 519681 and his Lean proof WeakDirectSum, whose parameters already give a correction O(d^(81/41)) over the complex numbers; this paper improves it to O(d^(17/9))). Read paper/quadratic-direct-sum-savings.pdf or its Markdown source. All theorems are proved on paper, given (P). The programs check finite identities and integer estimates only; they do not certify rank lower bounds.

## How to verify

Use Python 3.10 or later with its standard library and assertions enabled, from this directory.

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 ordinary_check.py --base
    python3 ordinary_check.py
    python3 ordinary_independent.py
    python3 cubic_check.py --base
    python3 cubic_check.py
    python3 cubic_independent.py
    python3 stress.py

On an Apple M5 Max, single process, the stress program took under two seconds (1.4–1.6 s in our replays; see logs/stress.log) and each other recorded run under half a second. See the timing logs in logs/. The stress program rejects 15 mutations of the programs, checks the integer screens used in the proofs, and checks that every program refuses to run under python -O.

## Expected output

    Four price gradients, 78 graph entries, eight exact aggregations.
    6588 contractions, exact sign orbit, price inequalities and balancing tests passed.
    812 desired monomials and 111 row recoveries checked.
    56 grouped evaluations, 44 forced zeros, 1191 parameter inequalities.
    Integer screens passed. Rejected 15 mutations and checked 5 optimized-mode refusals.

## Contents

- paper/: the paper (Markdown source and PDF) and the script that draws Figure 1.
- verify/: the five programs.
- logs/: replay logs from a fresh unzip.
- PRIOR_WORK_SWEEP_2026-12-23.md: the dated prior-work search log.

SHA256SUMS covers every other file in this archive. The text is licensed CC BY 4.0 and the code MIT (see LICENSE). Text and code were produced with substantial help from AI systems. The author directed the work. The proofs were checked by AI reviewers, not by human referees.
