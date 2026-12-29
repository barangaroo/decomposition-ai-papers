# Replaying the two moment inequalities

Extract into a fresh directory and use Python 3.10 or later. Only the standard library is required.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B cover.py
python3 -B incidence.py
python3 -B plateau.py
python3 -B polynomial.py
python3 -B frames.py
python3 -B cubes.py
python3 -B stress.py
~~~

On Linux use `sha256sum -c SHA256SUMS`. The archived transcripts are in logs. Build from PROOF.md with `bash paper/build.sh` using Pandoc and Tectonic.

* cover.py constructs all subsets of the binary cube closed under ternary addition and includes the empty set. It verifies all multiplicities in Section 6, the weighted neighbor terms, the final strict inequality and the localization constants. The separate incidence.py constructs the same family from zero sets of all 4096 affine maps into the binary cube. It totals the actual charges over subsets and uses the full binomial loss. It also checks inverse and transfer constants, including those for the wider transfer range in Yu’s Round 5.
* plateau.py checks the two halves of the scalar lemma on a determining grid of bidegree at most five and four. It checks every minimum and the localization constants. The independent polynomial.py multiplies integer coefficient tables and substitutes a positive variable for each half of the unit interval. It also checks the gap polynomial in Section 4.
* frames.py works with pairs of integers, using Walsh sums of Pauli coefficients. It checks real and imaginary rotations between the two blocks, with a single occupied string or two different strings for the smaller entries. All 120 tests use rational scales and compare exact fourth and eighth moments, including the explicit loss in (14).
* cubes.py counts weighted squares and cubes directly. It checks both recurrences at a further 67 flat ranks using intersections of four translated sets and two parallel squares.
* stress.py forces a failed inequality or changed identity in each other program. It checks that all seven entry points refuse optimized execution. It also checks the discarded trace at large scales, the syndrome inequality, the prefix difference argument, the bit-gap condition and the two-sided size condition.

The analytic claims are proved in PROOF.md. The supporting manuscript in sources is an exact copy of the companion proof used for the sharp contraction estimate and projection stability.
