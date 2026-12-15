# Conjecture 17 of Koutschan, Krattenthaler and Schlosser as a corollary of the proof of their Theorem 15: the recurrence for the polynomial factor in their Theorem 16 (computer-assisted)

Preprint, not peer reviewed. DOI 10.5281/zenodo.25077355.

The note shows that the third-order recurrence conjectured for the polynomial factor Pol_n(x) of the determinant in equation (8.10) of C. Koutschan, C. Krattenthaler and M. J. Schlosser, arXiv:2401.08481v1 (J. Symbolic Comput. 127 (2025) 102352), follows from the cofactor recurrences that the same authors established in their computer proof of Theorem 15. Those recurrences are used as published; their creative-telescoping certificates were not re-run. The same route was recorded earlier, as a conditional result, in issue 20468 of the trureturing repository (22 October 2026).

Contents:

- `paper/kks-conjecture-17.pdf` and `paper/kks-conjecture-17.md`: statement, derivation, prior work, scope.
- `verify/check_conjecture17_statement.py` with `verify/exact_common.py`: Python standard library only. Computes Pol_n(x) from the determinants in (8.10) at integer points and checks the conjectured recurrence for 1 <= n <= 8 at 2n + 7 points each, which proves it for these n; checks the three initial polynomials. Includes a mutation test.
- `verify/check_cofactor_relations.py`: Python standard library only. Computes the actual normalized cofactors of the matrices of (8.9) for sizes up to 14 at x = 1..6 and checks relations (1) and (2) of the note (78 and 132 evaluations). Includes mutation tests of both relations.
- `verify/conjecture_17_check.py`: needs SymPy. Checks that the coefficients of relation (3) equal those of the conjectured recurrence as polynomials; checks the initial polynomials symbolically and 96 determinants against the recurrence; with `--annc PATH`, checks that the j = 0 restrictions of the authors' second and third operators are the relations (2).
- `logs/reproduce.log`: output of a run from a fresh unzip, with the authors' file supplied.

Run (Python 3 with SymPy):

    bash ./reproduce.sh

or, with the authors' operator file, `bash ./reproduce.sh /path/to/detx41/annc.m`. Expected last line: `=== ALL REPRODUCE CHECKS COMPLETED WITHOUT A FAILED ASSERTION ===`. Runtime about 2 s on an Apple M5 Max (one thread), Python 3.9.6, SymPy 1.14.0. Without the argument the comparison with the authors' operators is skipped, and the script says so. The checks in `conjecture_17_check.py` are assert statements: do not run it with `python3 -O` (the script unsets `PYTHONOPTIMIZE`).

The authors' file `detx41/annc.m` is not included, because its licence is not stated. It is in `http://www.koutschan.de/data/det3/detx41.zip` (SHA-256 of the archive we used: `cc9e3d934f5c65f487e962b28624bac32b4119e9ca34d9dab811682e2e902405`). `conjecture_17_check.py` checks the SHA-256 of the extracted file before using it.

What the programs do not do: they do not show that the authors' recurrences hold for the cofactors at all sizes. That is the content of the published proof of Theorem 15, which was not re-run here.

`conjecture_17_check.py` was written with OpenAI Codex and edited with Anthropic Claude. The other programs were written with Anthropic Claude.

Licence: CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.
