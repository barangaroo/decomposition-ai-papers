# Replaying the Pauli moment calculations

Extract into a fresh directory. From the extracted folder run the following with Python 3.10 or later. All programs use the standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B split.py
python3 -B algebra.py
python3 -B blocks.py
python3 -B operators.py
python3 -B stability.py
python3 -B contrast.py
python3 -B stress.py
~~~

On Linux use `sha256sum -c SHA256SUMS` for the first command. Expected transcripts are in logs. The mathematical proofs are in PROOF.md. The programs check their finite calculations and examples. For typesetting from source, use `bash paper/build.sh` with Pandoc and Tectonic.

* split.py checks the polynomial identity after the two rational substitutions in the proof. Clearing denominators gives degrees at most five and four. The program checks a determining grid and both sides of the row bounds. It compares the integer prefix recurrence with explicit Walsh sums through dimension 256. The independent algebra.py multiplies the coefficients in the original variables, changes variables by the binomial theorem, and checks the row bounds by positive coefficients.
* blocks.py uses Gaussian integer pairs to calculate the fourth moments of positive contractions and the separate terms in the block identity. It also checks the mass in the anticommuting part, the complement identity and the continuous bound. The inputs include fractional singular values, rotations and coordinate equalities.
* operators.py uses integer Walsh transforms on the shifted diagonals of general matrices. The monomial test checks equality including phase and shift conditions exhaustively on its stated four-dimensional inputs. The additional tests use two Walsh frames with a prescribed list of singular values. Complex numbers hold bounded pairs of integers exactly. The construction uses only fourth roots of unity, addition and bounded integral products with magnitude below 65536. All fourth powers and subsequent products are computed as integers.
* stability.py counts nearly satisfied checks on rationally rotated projections, follows the rank recurrence through 4096, and enumerates the affine bit law. It also constructs all 64 compressions in the last example and recovers their singular values from their small Gram blocks. The actual value is computed by cube faces. The separate contrast.py uses Walsh sums for purity, recovers polynomials by finite differences, and compares their low coefficients to direct trace moments. It independently evaluates the rank-five obstruction using the formula for each trace norm.
* stress.py checks the quarter grid, the failure of extending integer dilation to fractional inputs, the small constants, mutations of four calculations and the refusal of all entry points under optimized execution.
