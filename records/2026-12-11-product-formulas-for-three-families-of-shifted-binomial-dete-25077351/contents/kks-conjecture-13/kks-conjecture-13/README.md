# Product formulas for three families of shifted binomial determinants: Conjecture 13 of Koutschan, Krattenthaler and Schlosser in the range n >= max(1, x) (computer-assisted)

Preprint, not peer reviewed. DOI 10.5281/zenodo.25077351.

The paper proves equations (7.19)-(7.21) of C. Koutschan, C. Krattenthaler and M. J. Schlosser, arXiv:2401.08481v1 (J. Symbolic Comput. 127 (2025) 102352), for all integers x >= 0 and n >= max(1, x). It uses Theorem 12 of that paper as published, for the values of the determinants with x = 0; only the case n = x is independent of it. The conjecture as printed also includes n = x = 0, where it fails. The proof is written out in the paper, except for one identity between rational functions of x in Section 5, which is checked by `normalisation_check.py` and `product_check.py`.

Contents:

- `paper/kks-conjecture-13.pdf` and `paper/kks-conjecture-13.tex`: statements, proofs, prior work, scope.
- `verify/check_conjecture13_statement.py` with `verify/exact_common.py`: Python standard library only. Builds the matrices from the definition and compares exact determinants with the printed right-hand sides of (7.19)-(7.21) for 0 <= x <= 12 and max(1, x) <= n <= x + 8 (348 cases). Tests Lemma 1 (324 cases) and Lemma 2 (250 cases) directly. Counts the cases 1 <= n < x <= 12 where the printed formula fails (187 of 198). Includes a mutation test.
- `verify/normalisation_check.py`: needs SymPy. Compares the diagonal value given by Lemma 2 with the printed right-hand sides at n = x for 1 <= x <= 60, exactly; compares the three-step quotients displayed in Section 5 with exact values for 1 <= x <= 57; and checks that the quotient of the two displayed three-step ratios simplifies to 1 as a function of x. Includes a mutation test.
- `verify/product_check.py`: needs SymPy. A second implementation of the same three-step identity and of the nine base values in the table of Section 5.
- `verify/verify.py`: needs SymPy. For each shift 1 <= x <= 24, finite-window checks of the diagonal value and of the column relations used in the proof of Lemma 1. It computes no determinant with n > x.
- `logs/reproduce.log`: output of a run from a fresh unzip.

Run (Python 3 with SymPy):

    bash ./reproduce.sh

Expected last line: `=== ALL REPRODUCE CHECKS COMPLETED WITHOUT A FAILED ASSERTION ===`. Runtime about 45 s on an Apple M5 Max (one thread), Python 3.9.6, SymPy 1.14.0; `verify.py` takes about 40 s of that (between 40 and 44 s in four runs).

What the programs do not do: apart from the one rational-function identity, they do not check the proof. They test finite ranges, which proves nothing about larger x or n. They do not check Theorem 12 of the source paper.

`product_check.py` and `verify.py` were written with OpenAI Codex. The other two programs and `exact_common.py` were written with Anthropic Claude. No third-party code or data is included.

Licence: CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.
