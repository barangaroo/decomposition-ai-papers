# The four-step binomial determinant products (10.5)-(10.7) of Koutschan, Krattenthaler and Schlosser, by octahedral harmonics (computer-assisted)

Preprint, not peer reviewed. DOI 10.5281/zenodo.25077353.

The paper proves equations (10.5)-(10.9) of Conjecture 23 of C. Koutschan, C. Krattenthaler and M. J. Schlosser, arXiv:2401.08481v1 (J. Symbolic Comput. 127 (2025) 102352), for every n >= 1. Equations (10.8) and (10.9) were proved earlier by Chen, Chern and Yoshida (arXiv:2507.15665v2, Theorem 5.1); (10.5), (10.6) and (10.7) are the cases for which we found no earlier proof. The proof is computer-assisted in its last step: twenty symbolic step identities and the base cases n <= 16 are verified by `verify/harmonic_product_check.py` and are not written out in the paper.

Contents:

- `paper/kks-four-step-products.pdf` and `.tex`: statements, proofs, prior work, scope.
- `verify/check_fourstep_statement.py` with `verify/exact_common.py`: Python standard library only. Builds the five matrices from the definition and compares exact determinants with the printed products (10.5)-(10.9) for 1 <= n <= 24. Includes a mutation test.
- `verify/harmonic_product_check.py`: needs SymPy. The twenty symbolic step identities (with a mutation test); 220 exact comparisons of the encoded step with the ratio computed from the Gram formula (H1); the base cases 1 <= n <= 16; formula (H1) against direct Gram determinants for L < 48; the thirteen rows of Corollary 2 against direct determinants for 1 <= n <= 16.
- `verify/second_step_check.py`, `verify/base_values_check.py`: need SymPy. A second, separately written check of the step identities and of the base values.
- `verify/four_step_compression_check.py`: needs SymPy. The reduction (K1) and the Gram determinant link against direct determinants, and checks of intermediate reductions that the paper does not use. `verify/conjecture_21_check.py` and `verify/equation_10_7_check.py` are helper modules it imports.
- `verify/dunkl_comparison.py`: needs SymPy. Compares the closed formula for the Fischer-level determinant behind (H1), for the character with eta = 0, with the formula of Theorem 3 of Dunkl (arXiv:math/0207122v1) for 2 <= n <= 40 (78 cases). It compares formulas and is not a derivation.
- `logs/reproduce.log`: output of a run from a fresh unzip.

Run (Python 3 with SymPy):

    bash ./reproduce.sh

Expected last line: `=== ALL REPRODUCE CHECKS COMPLETED WITHOUT A FAILED ASSERTION ===`. Runtime about 16 s on an Apple M5 Max (one thread), Python 3.9.6, SymPy 1.14.0. The checks are assert statements: do not run the programs with `python3 -O` (the script unsets `PYTHONOPTIMIZE`).

What the programs do not do: they do not check the proofs of the reduction (K1), of the projection link or of the Gram formula (H1); they test those on finite ranges only. They do not check the identities (10.10)-(10.12), on which Corollary 2 is conditional.

`check_fourstep_statement.py`, `dunkl_comparison.py` and `exact_common.py` were written with Anthropic Claude. The other programs were written with OpenAI Codex; the assertion that ties the encoded step to (H1) in `harmonic_product_check.py` was added with Anthropic Claude. No third-party code or data is included.

Licence: CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.
