# decomposition.ai papers: proofs, certificates and verifiers

[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--2870--4637-a6ce39)](https://orcid.org/0009-0005-2870-4637) ![Papers](https://img.shields.io/badge/papers-269-blue) [![Website](https://img.shields.io/badge/web-decomposition.ai%2Fpapers-black)](https://decomposition.ai/papers/)

269 mathematics papers from the decomposition.ai lab, each with its full verification package: exact certificates, independent verifier programs (Python, C++) and Lean 4 proofs. Every paper has a permanent DOI on Zenodo and a page at [decomposition.ai/papers](https://decomposition.ai/papers/). Author: Aditya Reddy Pullagurla.

Topics include: computer-assisted proof, lean 4, tensor rank, formal verification, bilinear complexity, border rank, finite fields, interval arithmetic, exact arithmetic, discrete geometry, hadwiger covering problem, exact certificates, tensor decomposition, illumination, comon's conjecture, waring rank, conditional result, voronoi cell, exact rational arithmetic, bodies of constant width, cubic forms, symmetric border rank, secant varieties, hadwiger-nelson problem, lattice coloring, e8 lattice, chromatic number of euclidean space, polynomial multiplication, gradient descent, stepsize schedules, smooth convex optimization, mathlib, semidefinite programming, convex bodies, homothetic covering, convex geometry, polynomial interpolation, chromatic number, lattice covering, covering density.

## Flagship: The chromatic numbers of ℝ⁵, ℝ⁶ and ℝ⁷ are at most 124, 320 and 832

Lattice colourings of Euclidean space with no two points at distance 1 in the same colour, lowering the previous bounds 132, 343 and 1029. All three proofs are checked in the Lean 4 kernel (decide +kernel, no native_decide).

- [The chromatic number of ℝ⁵ is at most 124](records/2026-11-25-the-chromatic-number-of-is-at-most-124-24521413) (2026-11-25, [doi:10.5281/zenodo.24521413](https://doi.org/10.5281/zenodo.24521413))
- [The chromatic number of ℝ⁶ is at most 320](records/2026-11-25-the-chromatic-number-of-is-at-most-320-24521608) (2026-11-25, [doi:10.5281/zenodo.24521608](https://doi.org/10.5281/zenodo.24521608))
- [The chromatic number of ℝ⁷ is at most 832](records/2026-11-25-the-chromatic-number-of-is-at-most-832-24523816) (2026-11-25, [doi:10.5281/zenodo.24523816](https://doi.org/10.5281/zenodo.24523816))
- [Kernel-checked Lean 4 proofs that the chromatic numbers of ℝ⁵, ℝ⁶ and ℝ⁷ are at most 124, 320 and 832](records/2026-12-24-kernel-checked-lean-4-proofs-that-the-chromatic-numbers-of-a-25601808) (2026-12-24, [doi:10.5281/zenodo.25601808](https://doi.org/10.5281/zenodo.25601808))

## Browse by field

| Field | Papers | Topics |
|---|---|---|
| [Tensor Rank and Algebraic Complexity](INDEX.md#tensor-rank-and-algebraic-complexity) | 61 | Tensor Rank, Rigidity & Complexity, SO(3) Kernels |
| [Geometry, Lattices and Coverings](INDEX.md#geometry-lattices-and-coverings) | 58 | Discrete Geometry, Hadwiger & Illumination, Lattice Coverings, Chromatic Number, Convex Geometry, Forbidden Intervals |
| [Combinatorics](INDEX.md#combinatorics) | 37 | Graphs and Networks, Additive Combinatorics, Extremal Combinatorics, Symbolic Combinatorics, Ramsey Theory |
| [Algebra and Representation Theory](INDEX.md#algebra-and-representation-theory) | 26 | Representation Theory, Algebra & Geometry, Polynomial Interpolation & Codes, Operator Algebras, Quantum Categories, Universal Algebra |
| [Quantum Information and Physics](INDEX.md#quantum-information-and-physics) | 26 | Quantum Information, Quantum Control & Optics, Mathematical Physics, Quantum Algorithms |
| [Analysis and Spectral Geometry](INDEX.md#analysis-and-spectral-geometry) | 14 | Spectral Geometry, Harmonic Analysis & Fuglede, Dynamical Systems, Matrix & Polynomial Inequalities |
| [Number Theory](INDEX.md#number-theory) | 11 | Diophantine Equations, Diophantine Geometry, Analytic Number Theory, Automorphic Forms & Langlands |
| [Optimization and Machine Learning](INDEX.md#optimization-and-machine-learning) | 11 | Optimization & Dynamics, Machine Learning & Formal |
| [Formal Verification](INDEX.md#formal-verification) | 9 | Formal Audits & Bridges |
| [Probability and Stochastic Geometry](INDEX.md#probability-and-stochastic-geometry) | 8 | Random Topology, Comparison of Experiments, Random Graphs |
| [Cryptography](INDEX.md#cryptography) | 4 | Pseudorandomness & Mirror Theory |
| [Topology](INDEX.md#topology) | 3 | Quantum Topology & q-Series, Manifold Topology |
| [Algorithms and Data Structures](INDEX.md#algorithms-and-data-structures) | 1 | Data Structure Lower Bounds |

## Find a paper

- **[INDEX.md](INDEX.md)**: all 269 papers grouped by field and topic, with DOIs.
- **records/**: one folder per paper. Each has the files exactly as on Zenodo (MD5 checked), a README with the abstract, BibTeX and links, and any zip archive unpacked under `contents/` so code and proofs can be read here. Unpacked files over 5 MB stay in the zip and are listed in `OMITTED_LARGE_FILES.txt`.

## Latest papers

- [When does a random graph contain a given graph? The second Kahn–Kalai bound with coefficient 51.4](records/2026-12-31-when-does-a-random-graph-contain-a-given-graph-the-second-ka-25807134) (2026-12-31, [doi:10.5281/zenodo.25807134](https://doi.org/10.5281/zenodo.25807134))
- [Cases of Takanashi's Conjecture 5.11 and of weak transfer from G₂ to GL₇, assuming the Lean library constantterm/gln](records/2026-12-30-cases-of-takanashi-s-conjecture-5-11-and-of-weak-transfer-fr-25785926) (2026-12-30, [doi:10.5281/zenodo.25785926](https://doi.org/10.5281/zenodo.25785926))
- [Patarin's mirror inequality fails at component size N¹ᐟ⁴ in linear groups; one public permutation gives Nᵗᐟ⁽ᵗ⁺¹⁾ PRF security given large cyclic quotients](records/2026-12-30-patarin-s-mirror-inequality-fails-at-component-size-n-in-lin-25784799) (2026-12-30, [doi:10.5281/zenodo.25784799](https://doi.org/10.5281/zenodo.25784799))
- [An equilateral triangle cannot be divided into five congruent connected open sets (computer-assisted)](records/2026-12-30-an-equilateral-triangle-cannot-be-divided-into-five-congruen-25775710) (2026-12-30, [doi:10.5281/zenodo.25775710](https://doi.org/10.5281/zenodo.25775710))
- [Gradient descent with any number of steps: no small change improves a best Grimmer–Shu–Wang schedule for the final gradient (computer-assisted)](records/2026-12-30-gradient-descent-with-any-number-of-steps-no-small-change-im-25772158) (2026-12-30, [doi:10.5281/zenodo.25772158](https://doi.org/10.5281/zenodo.25772158))
- [Lee-metric linear covering codes over odd prime fields: for fixed radius R ≥ 2, asymptotic density at most 2ᴿ⁻¹ in every codimension](records/2026-12-30-lee-metric-linear-covering-codes-over-odd-prime-fields-for-f-25771278) (2026-12-30, [doi:10.5281/zenodo.25771278](https://doi.org/10.5281/zenodo.25771278))
- [Every finite forest has a unimodal domination polynomial (computer-assisted proof)](records/2026-12-30-every-finite-forest-has-a-unimodal-domination-polynomial-com-25770740) (2026-12-30, [doi:10.5281/zenodo.25770740](https://doi.org/10.5281/zenodo.25770740))
- [Smallest additive bases in powers of abelian groups of squarefree exponent attain the counting bound asymptotically, under a size condition](records/2026-12-30-smallest-additive-bases-in-powers-of-abelian-groups-of-squar-25770678) (2026-12-30, [doi:10.5281/zenodo.25770678](https://doi.org/10.5281/zenodo.25770678))
- [Patarin's mirror inequality for distinct solutions of group equations: where it fails in cyclic and abelian groups, and many forbidden values](records/2026-12-30-patarin-s-mirror-inequality-for-distinct-solutions-of-group-25769629) (2026-12-30, [doi:10.5281/zenodo.25769629](https://doi.org/10.5281/zenodo.25769629))
- [Exactly k+2 translates are needed for a zero intersection: subspaces built from k-planes inside (k+1)-planes in representations of GL, Sp and SO](records/2026-12-30-exactly-k-2-translates-are-needed-for-a-zero-intersection-su-25768917) (2026-12-30, [doi:10.5281/zenodo.25768917](https://doi.org/10.5281/zenodo.25768917))
- [Zero-error codes for odd-cycle channels: smaller upper bounds for cycles of length 2ᵈ+1 and for powers of the nine-cycle](records/2026-12-30-zero-error-codes-for-odd-cycle-channels-smaller-upper-bounds-25768079) (2026-12-30, [doi:10.5281/zenodo.25768079](https://doi.org/10.5281/zenodo.25768079))
- [Gradient descent with up to 25 steps: no small change improves the best Grimmer–Shu–Wang step sizes for the final gradient (computer-assisted)](records/2026-12-30-gradient-descent-with-up-to-25-steps-no-small-change-improve-25767043) (2026-12-30, [doi:10.5281/zenodo.25767043](https://doi.org/10.5281/zenodo.25767043))
- [A pseudorandom function from one public permutation and three keys over any finite group, with advantage O((q_π²q_c/α+q_c²)/N²)](records/2026-12-30-a-pseudorandom-function-from-one-public-permutation-and-thre-25766835) (2026-12-30, [doi:10.5281/zenodo.25766835](https://doi.org/10.5281/zenodo.25766835))
- [Exactly three translates are needed for a zero intersection: two infinite families of subspaces in irreducible representations of Sp₄(ℂ)](records/2026-12-30-exactly-three-translates-are-needed-for-a-zero-intersection-25762119) (2026-12-30, [doi:10.5281/zenodo.25762119](https://doi.org/10.5281/zenodo.25762119))
- [Acyclic products P₁⋯P_t=λ of values of t≥3 independent permutations: distinct-value solutions number at least (1−o(1)) times the average when Σⱼnⱼ²=o(N)](records/2026-12-29-acyclic-products-p-p-t-of-values-of-t-3-independent-permutat-25762218) (2026-12-29, [doi:10.5281/zenodo.25762218](https://doi.org/10.5281/zenodo.25762218))
- [Gradient descent on smooth convex functions: all worst-case optimal step sizes for a small final gradient, up to five steps (computer-assisted)](records/2026-12-29-gradient-descent-on-smooth-convex-functions-all-worst-case-o-25759359) (2026-12-29, [doi:10.5281/zenodo.25759359](https://doi.org/10.5281/zenodo.25759359))
- [Five-step gradient descent on smooth convex functions has exactly one worst-case optimal choice of step sizes, the Grimmer–Shu–Wang schedule (computer-assisted)](records/2026-12-29-five-step-gradient-descent-on-smooth-convex-functions-has-ex-25751327) (2026-12-29, [doi:10.5281/zenodo.25751327](https://doi.org/10.5281/zenodo.25751327))
- [The minimum over local unitaries of the second stabilizer Rényi entropy of bipartite qubit states with equal Schmidt coefficients](records/2026-12-29-the-minimum-over-local-unitaries-of-the-second-stabilizer-r-25747806) (2026-12-29, [doi:10.5281/zenodo.25747806](https://doi.org/10.5281/zenodo.25747806))
- [One Schmidt ordering minimizes the second stabiliser Rényi entropy for two five-level systems](records/2026-12-29-one-schmidt-ordering-minimizes-the-second-stabiliser-r-nyi-e-25745021) (2026-12-29, [doi:10.5281/zenodo.25745021](https://doi.org/10.5281/zenodo.25745021))
- [Algebraic cables of positive torus knots satisfy strange identities at all roots of unity, and positively twisted cables have positive Fishburn expansions](records/2026-12-29-algebraic-cables-of-positive-torus-knots-satisfy-strange-ide-25730660) (2026-12-29, [doi:10.5281/zenodo.25730660](https://doi.org/10.5281/zenodo.25730660))
- [Leake–Ryder conjectures on finite free convolutions: Horn triples are necessary exactly up to degree three, multiaffine inclusion exactly up to two variables](records/2026-12-29-leake-ryder-conjectures-on-finite-free-convolutions-horn-tri-25729995) (2026-12-29, [doi:10.5281/zenodo.25729995](https://doi.org/10.5281/zenodo.25729995))
- [The Hikami and Ahlgren–Kim–Lovejoy q-series have strictly positive integer coefficients under the substitutions 1−q, 1/(1+q) and (1−q)/(1+q)](records/2026-12-29-the-hikami-and-ahlgren-kim-lovejoy-q-series-have-strictly-po-25725718) (2026-12-29, [doi:10.5281/zenodo.25725718](https://doi.org/10.5281/zenodo.25725718))
- [Among trees of the same order, paths minimize homomorphisms into complete multipartite graphs with at most four distinct part sizes](records/2026-12-28-among-trees-of-the-same-order-paths-minimize-homomorphisms-i-25716452) (2026-12-28, [doi:10.5281/zenodo.25716452](https://doi.org/10.5281/zenodo.25716452))
- [Which tables of mapping degrees occur between closed manifolds? Program-listed tables occur exactly when they obey the constant-map, identity and composition conditions](records/2026-12-28-which-tables-of-mapping-degrees-occur-between-closed-manifol-25713830) (2026-12-28, [doi:10.5281/zenodo.25713830](https://doi.org/10.5281/zenodo.25713830))
- [Which numbers of independent draws make one sum's expected shortfall dominate another's? Any addition-closed set, for every power at once](records/2026-12-28-which-numbers-of-independent-draws-make-one-sum-s-expected-s-25712125) (2026-12-28, [doi:10.5281/zenodo.25712125](https://doi.org/10.5281/zenodo.25712125))

[All 269 papers →](INDEX.md)

## Citing

Cite the paper's DOI. The Zenodo record is the version of record. Each paper keeps the license shown in its README (papers CC BY 4.0, code as stated).
