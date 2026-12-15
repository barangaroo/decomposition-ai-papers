# Strong Graded-Locality and Graded-Local Conformal Nets for Simple CFT-Type $C_2$-Cofinite Unitary Vertex Operator Superalgebras

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-13. doi:10.5281/zenodo.25152800. Preprint, not peer reviewed.

## What this archive contains

The paper proves that every simple, CFT-type, $C_2$-cofinite unitary vertex operator superalgebra (VOSA) $V = V_{\bar 0} \oplus V_{\bar 1}$ satisfies fermionic energy bounds of order $0$ in weight $d = \tfrac{1}{2}$ and of order $d - 1$ in every odd weight $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 1}$, is strongly graded-local, and generates a unique (up to isomorphism) irreducible graded-local conformal net $\mathcal{A}_V$ on $S^1$ (Theorem 1). This answers Conjecture 4.33 of Carpi, Gaudio, and Hillier (`arXiv:2304.14263v3`, *Rev. Math. Phys.* 38 (2026), 2550026) across the $C_2$-cofinite class, without rationality or $N = 1$ superconformal hypotheses.

**External dependency attribution:** OpenAI's unrefereed preprint *Strongly rational unitary vertex operator algebras and conformal nets* (September 25, 2026) and its comparator challenge `ComparatorChallenges/VertexAlgebraNet.lean` (`main`) assume a **strongly rational** bosonic VOA (`IsStronglyRational`). For the non-rational $C_2$-cofinite case, Theorem 1 and Propositions 5--6 import **three internal Lean 4 lemmas** from `openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (`ConformalNetContinuation.lean:76`, `ModuleOptimalEnergy.lean:59`, `ModuleCurrentEnergy.lean:16`) whose hypotheses require only `C2Cofinite` and whose module structures (`GradingRestrictedModule` and `GradingRestrictedModule.UnitaryStructure`) sit outside `VertexAlgebraNet.lean`. Section 4.1 and `lean_audit/` document our line-by-line definition-faithfulness audit and independent Lean `v4.34.1` `#print axioms` and `leanchecker` verification (exit 0, `111.40 s`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

When $V_{\bar 0}$ is strongly rational (equivalently $V$ is strongly rational by Höhn--Möller `arXiv:2303.17190v2` Propositions 2.4 and 2.6 and Carpi--Gaudio `arXiv:2506.04270v2` Remark 4.2), the bosonic inputs come directly from OpenAI's preprint (Theorems 1.1 and 3.1, Corollary 3.4), and $\mathcal{A}_V$ is completely rational (Corollary 3). Combining Theorem 1 with Gaudio's $c = 24$ unitarity results (`arXiv:2410.07099v2`, Proposition 3.5 and Theorem 3.6) gives an independent direct analytic proof of strong graded-locality and holomorphic graded-local conformal nets for all 59 glueing-type-III nice holomorphic $c = 24$ VOSAs with trivial weight-$\tfrac{1}{2}$ subspace left open in Gaudio's Section 1, Theorem 3.10, and Remark 3.13 toward Conjecture 3.14, completing all 969 classified nice holomorphic $c = 24$ VOSAs (968 cases plus $VB^\natural \hat\otimes F$ in Höhn--Möller Theorem 8.3 and Remark 8.4, totaled as 969 in Gaudio Section 1) modulo hypothetical fake copies of $VB^\natural$ or $VB^\natural \hat\otimes F$ whose unitarity remains open (Corollary 2); as noted in the paper, the $c < 24$ cases are already proved in Gaudio Corollary 3.11, and the 59 strongly rational $c = 24$ cases also follow directly from OpenAI Theorems 1.1 and 8.1 together with Gaudio Lemma 2.39.

The proofs of Theorem 1, Corollaries 2--3, and Propositions 4--6 are analytic on paper (not formalized in a proof assistant). The companion Python scripts in `verify/` provide auxiliary algebraic consistency checks, direct actual-VOSA Fock-space operator-norm tests, symbolic, quadrature, and mutation stress checks (Computational result 7).

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and compiled PDF. |
| `lean_audit/` | Independent Lean `v4.34.1` audit of the three upstream internal bosonic lemmas in `openai/math` (`check_vosa.lean`, `axioms.log`, `leanchecker_vosa.log`, and `README.md` with definition-by-definition faithfulness table). |
| `verify/verify.py` | Core symbolic, algebraic consistency, and numerical verifier: CGH adjoint signs and $\alpha_d$ involutions (6 weights $d = \tfrac{1}{2}..\tfrac{11}{2}$), 8-dim CAR Fock space + Klein twist $Z A_2 Z^* = -i\Gamma A_2$, $N = 1$ Borcherds and odd-exponent algebraic consistency checks (Checks 2B--2C), symbolic Faà di Bruno identity + $C^k$ decay ($k = 0..6$, $s \in \{\tfrac{3}{2}, \tfrac{5}{2}\}$, $\varepsilon \ge 10^{-12}$), asymmetric $\tau_n$ containment and $z = -1$ cutoff (10 configs), and symbolic Miyamoto $\det A(x) \in \{\pm 1\}$ (24 matrices, $Q = 1..6$). |
| `verify/stress.py` | Independent recomputation, actual-VOSA Fock-space, boundary, and mutation stress suite: stage-by-stage Pascal elimination verifying $A^{(s)}(x)$ and Proposition 4 Borcherds sign/index identities (32 matrices, $Q = 1..8$, no `Matrix.det()`), 16-dim Jordan--Wigner Pauli CAR Fock space, composite $12 \times 128$ Gauss--Legendre quadrature cross-check against `scipy.integrate.quad` (max rel diff $6.31 \times 10^{-16}$), explicit flat-bump difference spanning $g = f_2^{d-1} - f_1^{d-1}$ on $I$ and $I'$, symbolic $m = 2$ Cauchy-kernel expansions and Driessler--Fröhlich spectral domination, direct actual-VOSA Fock-space operator-norm tests of Proposition 5 on $F^{\otimes 3}$ ($d = \tfrac{3}{2}$, $h \le 7$, exact $\|b_{1/2}|_{V_h}\|^2 = 2h - 1$) and $F^{\otimes 5}$ ($d = \tfrac{5}{2}$, $h \le 5$, max ratios $0.27928 < 0.30$, $0.20134 < 0.25$, $0.40134 < 0.45$), 3 boundary checks (extending weights to 11 weights $d = \tfrac{1}{2}..\tfrac{21}{2}$), and 10 rejected adversarial mutations (including polynomial-zero divergence and `python3 -O` refusal). |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `optimized_refused.log`, `checksums.log`) with local machine paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-13.md` | Dated prior-work search log across arXiv, OpenAlex, Zenodo, Hexagon Math, Palomar, GitHub, and the web (searched 2026-12-13). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (original Python code) and CC BY 4.0 (original text and logs). |

## How to verify

Requirements: Python 3.9 or later with `numpy`, `scipy`, and `sympy`, and assertions enabled (do not pass `-O`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
python3 -O verify.py   # must exit nonzero with RuntimeError
python3 -O stress.py   # must exit nonzero with RuntimeError
```

Expected key output lines:

```text
CORE_VOSA_CHECKS_OK: 6 weights, 8-dim CAR + Klein twist, N=1 & exponent consistency, Faa di Bruno k=0..6 (s=3/2,5/2), 10 asymmetric tau_n configs, 24 Miyamoto matrices det in {+1,-1}
STRESS_VOSA_CHECKS_OK: 6 independent recomputations (incl. F^3 & F^5 Fock norms), 3 boundary checks, 10 mutations rejected (incl. -O refusal), 0 failures
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`): `verify.py` under 4 s, `stress.py` under 2 s.

## What the programs do and do not check

Every summary line in `verify/verify.py` and `verify/stress.py` is printed only after explicit assertions pass, both scripts refuse execution under `python3 -O`, and 10 adversarial mutations are asserted to fail in `stress.py`. Checks 2B and 2C in `verify.py` are algebraic consistency checks (not independent verifications of analytic energy bounds); direct operator-norm testing of Proposition 5 on actual free-fermion VOSAs ($F^{\otimes 3}$ and $F^{\otimes 5}$) is performed in `stress.py` (`Indep F`). Exact rational (`Fraction`) and symbolic (`SymPy` over $\mathbb{Q}[x]$) arithmetic is used for the adjoint-sign, involution, Borcherds sign/index, Faà di Bruno symbolic identity, Miyamoto determinant / Pascal elimination, $m = 2$ Cauchy-kernel, and polynomial-zero mutation checks; IEEE-754 double-precision arithmetic is used for the numerical sanity, quadrature, and Fock-space eigenvalue checks. The Python scripts do not mechanically verify the infinite-dimensional Hilbert-space or algebraic proofs of Theorem 1, Corollaries 2--3, or Propositions 4--6; the independent Lean `v4.34.1` `leanchecker` logs for the upstream bosonic lemmas are preserved in `lean_audit/`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
