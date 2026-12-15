# Zenodo upload metadata (version 1)

Upload page: https://zenodo.org/uploads/new

## Files
1. `paper/exact_rectangular_matrix_multiplication.pdf` (the paper; shows in Zenodo's preview)
2. `omega-nine-fourths-kit-v1.zip` (LaTeX source; Lean 4 modules `MultiplicationGateBound.lean`, `NonscalarGateBound.lean`, `RectangularGateBound.lean`; the Comparator challenge; `verify_openai_math.sh`; axiom and Comparator logs; licences)

## Form fields
- **DOI:** "No, I need one" → "Get a DOI now!"
- **Resource type:** Publication / Preprint
- **Publication date:** 2026-11-25
- **Title:** Exact Rectangular Matrix Multiplication Exponents and Rigidity Over Every Commutative Ring: An Exposition of the Strong Minimum Principle on Spectral Tripods, Nonscalar Gate Formalization, and Algorithmic Consequences
- **Creators:** Pullagurla, Aditya Reddy; affiliation Independent Researcher
- **Licence:** Creative Commons Attribution 4.0 International. The Lean files and scripts inside the zip are Apache-2.0, as stated in its `LICENSE`.
- **Language:** English. **Version:** v1

## Description
```
An exposition, independent kernel re-check and partial extension of OpenAI's November 24, 2026 release "The matrix multiplication exponent is nine fourths" (github.com/openai/math, Family 379, commit 3344da5).

1. Exact rectangular exponent. The preprint proves $\omega_F = 9/4$ over every field $F$ and bounds the dual exponent only by $1/2 \le \alpha_F \le 2/3$. The accompanying Lean 4 library proves more: for every nonzero commutative ring $A$ and weights sorted as $x \ge y \ge z \ge 0$, $\omega(A;a,b,c) = x + y + \max(0,(x+y)z - xy)^2/(4xyz)$, so $\alpha(A;x,y) = xy/(x+y)$ and $\alpha = 1/2$. We give a human-readable account: a Cauchy–Schwarz computation of the support function of the harmonic polar body $\{d^*(x) \le 1\}$, the strong minimum principle for tripod defects (presented under Lean's Tripod and Comparison hypotheses), and the unconditional route through omega_eq_and_rigidity.

2. Corollary 1.2, formalized. The release lists the finite-size bound of $\lceil n^{9/4}/2 \rceil$ nonscalar multiplication or division gates as unformalized. Three short Lean 4 modules, built on OpenAI's library, prove it for every field and every $n \ge 2$ (multiplication by a field constant and division by a nonzero constant are free), and prove the rectangular form $\lceil \exp(U(\ln a, \ln c, \ln b))/2 \rceil \ge \lceil (abc)^{3/4}/2 \rceil$ for an $a \times b$ by $b \times c$ product. All theorems depend only on propext, Classical.choice and Quot.sound.

3. Verification. We built the needed part of the library (531 modules, including the proof of $\omega_F = 9/4$) and our modules with Lean v4.34.1 on macOS and Linux, and ran OpenAI's Comparator tool with the Lean kernel and with the independent nanoda kernel. Both OpenAI's MatrixExponent challenge and our NonscalarGateBound challenge passed every run. Logs are in the archive.

4. Algorithmic consequences. Under $\omega(1,k,1) = \max(2, 1 + k + 1/(4k))$: Zwick's APSP becomes $\tilde O(n^{5/2})$, Cohen–Lee–Song linear programming $\tilde O(n^{9/4})$, row/column dynamic matrix inverse $O(n^{3/2})$, and element-wise dynamic matrix inverse about $n^{1.3099}$ by the van den Brand–Nanongkai–Saranurak bound. We also give rough crossover estimates for Pass's constructive $\omega \le 9/4$ scheme under an explicit model.

The $\omega = 9/4$ and rectangular-exponent results and their formal proofs are OpenAI's. This deposit contributes the exposition, the Corollary 1.2 formalization and the independent re-check.
```

## Keywords
matrix multiplication exponent; rectangular matrix multiplication; algebraic complexity theory; arithmetic circuits; tensor rank; Lean 4; formal verification; fine-grained complexity

## Related works
- `https://github.com/openai/math`: Reviews (Software)
- `10.48550/arXiv.2610.28627`: Cites (Pass)
- `10.48550/arXiv.2610.10494`: Cites (Uznański)
- `10.48550/arXiv.2610.30054`: Cites (Amanov–van den Berg–Zuiddam)
- `10.48550/arXiv.2610.18914`: Cites (Lü)
