# Four alternating least-squares updates almost surely fit tensors with Gaussian-perturbed factors

**Linear width, prescribed ties**

Aditya Reddy Pullagurla · decomposition.ai · 2026-12-17  
Preprint, not peer reviewed

## What is included

[The manuscript](paper/four-update-als.pdf) gives a specified alternating least-squares method for [COLT Open Problem 2](https://proceedings.mlr.press/v336/arvanitakis26a.html) under the [TR-09 conventions](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/6376e582b51147383e3b3c516ad138c15ab652d2/tensor-computations/TR-09/README.md). For $r\ge1$, $n\ge\max(2,r)$ and any three real $n\times r$ base matrices, independent Gaussian perturbations of any common positive variance on the factors give exact fit almost surely, simultaneously for all specified coordinate starts. The method uses $8r-1$ slots with correlated initial columns. It chooses among tied minimizers. On success at most $2r-1$ terms are active. Equality holds almost surely by Theorem 3, which determines the minimum exact output length over the field of entries.

No floating-point guarantee is asserted. The results concern fitting the tensor. The rules do not attempt to recover its hidden factors. The title refers to the four-update theorem. A separate construction in §6 uses $6r-1$ slots. Section 9 attains the minimum throughout with three changes and a residual-dependent tie rule for $r\ge2$. For $r=1$ ordinary one-slot updates suffice. Section 10 gives a program with a different rule on exceptional inputs. Section 11 treats real roots. See §12 for the scope of the formal proof.

## Quick check from the archive root

~~~sh
shasum -a 256 -c SHA256SUMS
python3 verify/check.py
python3 verify/stress.py
~~~

The checks use Python's standard library and exact fractions. Use ordinary Python with assertions enabled. The two scripts took 6.26 s and 16.00 s respectively in the reference run on one CPU thread of an Apple M5 Max with Python 3.9.6. The reference logs are separate from the fresh extraction logs. Expect one checksum confirmation per listed file and the following output.

~~~text
Exact tensor fits: 28 (17 four-update, 11 coordinate-subset)
Basic least-squares solutions checked: 1400
Complete mode gradients checked: 233
Independent exact four-update reconstructions: 17
Independent exact coordinate-subset reconstructions: 11
Boundary inputs checked, including both extraction failures and tied poles
Rank-four control: the minimum-norm rule leaves positive error after four updates
Rejected mutations: 6
All four Python files refused optimized execution
~~~

The direct computation in [direct.py](verify/direct.py) uses dual vectors and orthogonalization. It checks the results from the full design and normal equations in [als.py](verify/als.py). These finite examples are separate from the universal proof.

## Replaying the minimum-norm comparison

Theorem 6 uses small matrix examples to show that the same start and order give exact fit at step four with minimum-norm ties precisely up through rank $3$, almost surely. It says nothing about later steps. The two certificate checks took 0.03 s and 0.95 s on the same machine. The modular calculation gives lower bounds and the uncompressed rational computation gives the exact ranks.

~~~sh
python3 verify/threshold.py
python3 verify/blocks.py
~~~

~~~text
size extra design augmented (rank lower bounds modulo 101)
1 1 1 1
2 3 4 4
3 5 9 9
4 7 12 14
5 9 15 18
4 0 12 14
5 0 15 18
6 0 18 22
7 0 21 26
Certified minimum-norm blocks: 9
Independent rational block checks: 9
Rejected block corruptions and singular inputs: 4
~~~

## Three updates at the exact field minimum

The first tie in §9 consults the common residual of all first-mode minimizers. A rule seeing only the restricted objective need not be able to make this choice. The four-update theorem stands separately. To try the shorter method use short.fit(T, r) in the code directory. The test below took 5.13 s on the same machine. It compares every coefficient to a separate formula in 34 runs on 10 distinct tensors. Further cases test the two choices of minimizers, 4 fallbacks, rejection of two invalid systems and a kernel perturbation at equal residual.

~~~sh
python3 verify/short_check.py
~~~

~~~text
Three-update fits matched by cardinal polynomials: 34
Distinct tensors: 10
Whole-mode gradients checked: 102
Nonparallel directions and distinct ties at equal objective confirmed.
Fallback cases: 4
Invalid systems rejected: 2
One kernel perturbation detected at equal residual.
~~~

## Fitting another tensor

From the archive root enter the code directory with `cd verify` and run this example in Python.

~~~python
import als
import check

T = check.sample(4, 3)
start = als.coordinate(4, 3, bits=(0, 0, 0))
run = als.fit(T, 3, frames=start, trace=True)
assert run.exact and not run.fallback
assert als.reproduces(T, run.factors)
X, Y, Z = run.factors
~~~

Supply integer or Fraction slices ordered as T[k][i][j]. A factor is a list of columns. Omitting frames draws the coordinate start. Use als.grid(n, r) for the dual-frame variant in §5 or method="plain" with coordinate starts for §6. A positive fallback number denotes the exceptional update at which the algorithm chose a maximal independent subset and stopped. The exact flag is checked separately. Only the stipulated success event carries the active-term guarantee.

## A four-update program on every real input

Section 10 gives a second rule for the exceptional cases. A correction by orthogonal projection completes each of the final three updates, even on singular inputs. In the reference run the test below took 3.78 s. It compares the output and proposal registers of [program.py](verify/program.py) to a separate elimination, also checking the proposals before correction.

~~~sh
python3 verify/program_check.py
~~~

~~~text
Cost bound by finite differences on two domains. Coefficients checked: 30
Register programs: 11 ordinary trajectories and 8 boundary cases
Whole-mode gradients: 76. Nonzero corrections: 16
Four rejected mutations and two optimized-mode refusals
~~~

To try this rule in the example above, run the following in the same Python session.

~~~python
import program

p = program.build(4, 3, (0, 0, 0))
X1, Y2, X3, Z4 = p.evaluate(T)
assert (X3, Y2, Z4) == run.factors
assert p.cost() <= 4400 * 4**3 * 3
~~~

## The formal result

The [main theorem](lean/TensorFit/Theorem.lean) includes the distribution, arbitrary bases, all coordinate starts, four minimizations against arbitrary alternative factor arrays and exact equality. [Optimal.lean](lean/TensorFit/Optimal.lean) gives the field minimum. [ShortField.lean](lean/TensorFit/ShortField.lean) proves attainment throughout the three updates of §9 for $r\ge2$. [TR09.lean](lean/TensorFit/TR09.lean) and [ArithRun.lean](lean/TensorFit/ArithRun.lean) cover the four-step programs of §10 and the $4400n^3r$ operation bound. [Classification.lean](lean/TensorFit/Classification.lean) proves the exact lengths over the field of the entries, its real radical closure and the reals. For $r\ge3$ even real radicals do not shorten the exact output. At $r=2$ they permit two terms.

Use Lean 4.34.1 via elan. The manifest pins Mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612. A clean build needs network access for these dependencies or a local copy at the pinned revisions.

~~~sh
cd lean
lake exe cache get
lake build TensorFit
lake env lean TensorFit.lean
lake env leanchecker --verbose TensorFit
~~~

The build and kernel replay should exit successfully. The axiom audit in [logs/axioms.log](logs/axioms.log) lists only propext, Classical.choice and Quot.sound. No challenge file was supplied by the problem sources. The correspondence with the question is documented in §§1–3 and 7–12. The Python code, the stopping rule in §2 and the equivalence between presentations on the success event are separate from the kernel proof.

## Regenerating the paper

~~~sh
cd paper
python3 figures/interpolate.py
pandoc four-update-als.md -o four-update-als.pdf --pdf-engine=tectonic
~~~

The figure generator checks the interpolation identities with fractions. PDF timestamps can vary. The dated prior-work notes distinguish primary texts and abstracts. We make no claim of priority.

AI systems contributed to the mathematical derivations, formalization, text, code and independent checks. The author directed the project.

