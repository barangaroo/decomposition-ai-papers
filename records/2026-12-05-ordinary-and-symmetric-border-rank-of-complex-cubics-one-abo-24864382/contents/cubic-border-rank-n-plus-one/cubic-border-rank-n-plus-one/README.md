# Ordinary and symmetric border rank of complex cubics one above the flattening bound

Author: Aditya Reddy Pullagurla (decomposition.ai), ORCID 0009-0005-2870-4637. Preprint, not peer reviewed.

## Contents
- `paper/paper.tex`, `paper/paper.pdf`: the paper with full proofs.
- `verify/exact.py`: exact rational arithmetic helpers (standard library only).
- `verify/verify_singular_hessian.py`: exact checks of the explicit degenerations used for cubics with vanishing Hessian in six and seven variables (Proposition 5.2), and of the two Terracini ranks used in Section 2.
- `verify/verify_border_examples.py`: exact checks of Examples 6.1 and 6.2 (the objects of Sections 3 and 4 on explicit cubics).
- `logs/`: output of a fresh run from this archive, and of the two mutation runs.
- `LICENSE`: CC BY 4.0 for the text and code.

## How to verify
Requires Python 3.8 or later, no other packages.

    cd verify
    python3 verify_singular_hessian.py
    python3 verify_border_examples.py

Expected output: one `ok:` line per check and a final line `DONE: every assertion held`; exit code 0. Each line is printed only after an assertion has succeeded. Runtime: under one second each on an Apple M-series laptop.

Mutation tests: `python3 verify_singular_hessian.py --mutate` changes one coefficient of the binary-cube dependence; `python3 verify_border_examples.py --mutate` changes one bordered corner. Both must stop with an `AssertionError` (exit code 1).

## What is and is not checked
The scripts check exact polynomial and matrix identities on explicit instances. They do not check the proofs of Theorems 3.3 and 4.2 and Proposition 4.1, which are written out in the paper, and they do not check the cited results (Koide's minimal-border-rank theorem, Li's five-variable theorem, the Gondim-Russo classification, and the smoothability theorems).
