# Replaying the inequalities

Extract into an empty directory and enter the extracted folder. Use Python 3.10 or later with assertions enabled. Only the standard library is needed.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B margins.py
python3 -B split.py
python3 -B recover.py
python3 -B bell.py
python3 -B stress.py
~~~

1. The marginal test checks all 256 binary success sets and both ends of each interval of the four dual rows. It recovers the coefficients of the one-variable differences and checks the four cutoffs.
2. The direct polynomial proof converts (16) to Bernstein coefficients and covers 53 terminal rectangles across eight problems. At most 13 bisections occur along a path. The comparison is strict for positive loss.
3. The independent proof interpolates (16) using integer Lagrange numerators and checks new evaluation points. It substitutes a positive half-line for each interval, clears denominators, and works in the monomial basis. Nonnegative coefficients, strict positivity of the final row at both ends, and strict positivity of the initial row away from zero give positivity for every allowed point. There are 86 terminal rectangles.
4. The integer tensor calculation compares affine-map sums with Pauli sums on complex Gram matrices. It counts all 256 pairs of bit words. Separately it checks the sharp value at ranks 3, 6, 12 and 24.
5. The stress test recomputes scalar signs, tests the inequality before splitting its cases at 2,142 rational inputs and checks rejection of four mutations and five optimized interpreter runs. These finite tests supplement the two proofs of the entire parameter rectangles.

Expected transcripts are in the logs folder. The proofs are in PROOF.md. Rebuilding the PDF uses Pandoc and Tectonic with the command bash paper/build.sh.

The companion archive sources/Mixed-boxes.zip supports only the application to mixed steps in Corollary 1. Extract it separately and follow its REPLAY.md if checking that application. Its proof text is also provided as sources/Mixed-boxes.md. The marginal table needed in both main theorems is proved again here.
