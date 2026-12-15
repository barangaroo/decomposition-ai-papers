---
title: "Strong Graded-Locality and Graded-Local Conformal Nets for Simple CFT-Type $C_2$-Cofinite Unitary Vertex Operator Superalgebras"
author: "Aditya Reddy Pullagurla (decomposition.ai)"
date: "2026-12-13 · doi:10.5281/zenodo.25152800 · Preprint, not peer reviewed"
geometry: margin=1in
fontsize: 11pt
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{xurl}
  - \usepackage{booktabs}
  - \usepackage{array}
  - \usepackage{fvextra}
  - \fvset{breaklines=true,fontsize=\footnotesize}
  - \renewcommand{\setminus}{\mathbin{\backslash}}
  - \emergencystretch=1.5em
---

# Abstract

We prove that every simple, CFT-type, $C_2$-cofinite unitary vertex operator superalgebra (VOSA) $V = V_{\bar 0} \oplus V_{\bar 1}$ satisfies fermionic energy bounds of order $0$ in weight $d = \tfrac{1}{2}$ and of order $d - 1$ in every odd weight $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 1}$, is strongly graded-local, and generates a unique (up to isomorphism) irreducible graded-local conformal net $\mathcal{A}_V$ on $S^1$ (Theorem 1). This answers Conjecture 4.33 of Carpi, Gaudio, and Hillier [CGH26] (arXiv:2304.14263v3) across the $C_2$-cofinite class, without assuming rationality of $V$ or $V_{\bar 0}$ and without requiring an $N = 1$ superconformal structure. For the non-rational $C_2$-cofinite case, Theorem 1 and Propositions 5--6 import three internal Lean 4 lemmas from OpenAI's unrefereed repository `openai/math` (commit `0a7d702ba`: `ConformalNetContinuation.lean:76`, `ModuleOptimalEnergy.lean:59`, `ModuleCurrentEnergy.lean:16`) whose hypotheses require only $C_2$-cofiniteness; OpenAI's accompanying preprint [OAI26] and its comparator-certified challenge `VertexAlgebraNet.lean` state results only for strongly rational bosonic VOAs, and the module definitions lie outside the comparator file. Section 4.1 gives a definition-by-definition faithfulness audit of those internal lemmas together with our independent Lean `v4.34.1` `leanchecker` and `#print axioms` logs (`lean_audit/`).

When $V_{\bar 0}$ is strongly rational (equivalently, $V$ is strongly rational by [HM24, Propositions 2.4 and 2.6] and [CG25, Remark 4.2]), the bosonic inputs come directly from OpenAI's paper [OAI26, Theorems 1.1 and 3.1, Corollary 3.4], and $\mathcal{A}_V$ is completely rational (Corollary 3). In particular, combining Theorem 1 with the $c = 24$ unitarity results of Gaudio [Gau25] (arXiv:2410.07099v2, Proposition 3.5 and Theorem 3.6) yields an independent direct analytic proof of strong graded-locality and holomorphic graded-local conformal nets for all 59 glueing-type-III nice holomorphic $c = 24$ VOSAs with trivial weight-$\tfrac{1}{2}$ subspace left open in [Gau25, Section 1, Theorem 3.10, and Remark 3.13] toward [Gau25, Conjecture 3.14], completing all 969 classified nice holomorphic $c = 24$ VOSAs (968 with nontrivial weight-$1$ or twisted weight-$1$ space plus $VB^\natural \hat\otimes F$ in [HM24, Theorem 8.3 and Remark 8.4], counted as 969 in [Gau25, Section 1]) modulo hypothetical fake copies of $VB^\natural$ or $VB^\natural \hat\otimes F$ whose unitarity remains open (Corollary 2); we note explicitly that the $c < 24$ cases are already proved in [Gau25, Corollary 3.11], and that the 59 strongly rational $c = 24$ cases also follow directly by combining [OAI26, Theorems 1.1 and 8.1] with [Gau25, Lemma 2.39] without needing the $C_2$-only extension of Theorem 1.

The proof is analytic on paper and proceeds in three parts: (i) a three-step self-contained superalgebra adaptation of Miyamoto [Miy13, Miy15] (without rationality) proving that $V_{\bar 1}$ is a $C_2$-cofinite $V_{\bar 0}$-module and $V_{\bar 0}$ is a simple CFT-type $C_2$-cofinite VOA, including the explicit $m = 2$ case of [Miy13, Lemma 3] (Proposition 4); (ii) exact anticommutator positivity in a Hermitian odd quasi-primary basis ($\alpha_d = (-1)^{2d^2 + d}\theta$, $b_r^* = +b_{-r}$) paired with the internal $C_2$-cofinite bosonic module energy lemmas on $V = V_{\bar 0} \oplus V_{\bar 1}$ (Proposition 5); and (iii) a half-integer, exponentially flat-bump, integer-power Driessler--Fröhlich locality proof on fixed intervals $I = (0, \pi)$ and $I' = (-\pi, 0)$ avoiding the $z = -1$ branch cut, closed via [CGH26, Theorem 6.4] (Proposition 6). Auxiliary Python verification scripts (`verify/verify.py` and `verify/stress.py`) perform algebraic consistency checks, exact Fock-space operator-norm tests on actual free-fermion VOSAs ($d = \tfrac{3}{2}, \tfrac{5}{2}$), symbolic and quadrature checks, and 10 rejected mutations (Computational result 7); the infinite-dimensional Hilbert-space and algebraic proofs of Theorem 1 and Corollaries 2--3 are proved on paper and are not formalized in a proof assistant. Preprint, not peer reviewed.

# 1. Introduction and prior work

Two mathematical formalizations of chiral conformal field theory on the circle $S^1$ coexist: the algebraic framework of vertex operator (super)algebras and the operator-algebraic framework of (graded-local) conformal nets of von Neumann algebras. For bosonic theories, Carpi, Kawahigashi, Longo, and Weiner [CKLW18] (arXiv:1503.01260v4, Theorems 6.8 and 8.1) established a correspondence from simple strongly local unitary vertex operator algebras (VOAs) to irreducible conformal nets and conjectured that every simple unitary VOA is strongly local [CKLW18, Conjecture 8.18]. Carpi, Tanimoto, and Weiner [CTW22, CTW23] (arXiv:2103.16475v5, Proposition 3.2, Theorems 3.4--3.5, Lemma 3.6, Theorem 3.7, and Remark 3.9) introduced a global-to-local energy estimate and Driessler--Fröhlich commutator criterion showing that order-$(d-1)$ energy bounds for Hermitian primary generators of integer weight $d \ge 2$ imply strong locality. Carpi and Tomassini [CT23] (arXiv:2303.14097v2) developed $C_2$-based exponential bounds and contraction estimates for bosonic VOA extensions.

For fermionic theories, Carpi, Gaudio, and Hillier [CGH26] (arXiv:2304.14263v3, *Rev. Math. Phys.* 38 (2026), 2550026) generalized the correspondence to simple unitary vertex operator superalgebras (VOSAs) and irreducible graded-local conformal nets on $S^1$ ([CGH26, Theorems 4.28 and 4.29]), and posed the following conjecture.

> **Conjecture 4.33 of [CGH26]** (arXiv:2304.14263v3, label \nolinkurl{conj:every_vosa_is_stongly_graded-local}): *Every simple unitary VOSA $V$ is strongly graded-local and thus it gives rise to a unique, up to isomorphism, irreducible graded-local conformal net $\mathcal{A}_V$.*

Prior to the present work, strong graded-locality for unitary VOSAs had been proved only for specific classes: positive-definite integral lattice VOSAs, unitary super-Virasoro and supercurrent models, $N = 1$ superconformal models classified by Johnson-Freyd, Duncan's super-moonshine VOSA $V^{f\natural}$, Höhn's shorter moonshine VOSA $VB^\natural$ [CGH26, Section 7], unitary minimal $W$-algebras [CG25] (arXiv:2506.04270v2), and VOSAs satisfying the conditional criterion [CGH26, Theorem 7.15], which requires both prior energy-boundedness and an $N = 1$ superconformal vector. For nice holomorphic VOSAs of central charge $c \le 24$, Gaudio [Gau25] (arXiv:2410.07099v2, *Ann. Henri Poincaré* 26 (2025), 4575--4616) proved unitarity for all 969 classified $c = 24$ nice holomorphic VOSAs with $V_{\bar 1} \ne 0$ (the 968 cases with nontrivial weight-$1$ or twisted weight-$1$ space plus $VB^\natural \hat\otimes F$ of Höhn and Möller [HM24, Theorem 8.3 and Remark 8.4], totaled as 969 in [Gau25, Section 1]; unitarity in [Gau25, Proposition 3.5 and Theorem 3.6], excluding hypothetical fake copies of $VB^\natural \hat\otimes F$ whose unitarity remains open) and for all nice holomorphic VOSAs with $c < 24$ ([Gau25, Corollary 3.7], excluding hypothetical fake copies of $VB^\natural$). Gaudio further proved strong graded-locality and holomorphicity of $\mathcal{A}_V$ for all $c < 24$ cases (excluding hypothetical fake copies of $VB^\natural$; [Gau25, Corollary 3.11]) and for 910 of the 969 classified $c = 24$ VOSAs ([Gau25, Section 1 and Theorem 3.10]), leaving the 59 $c = 24$ VOSAs of glueing type III with trivial weight-$\tfrac{1}{2}$ subspace ($V_{1/2} = 0$) open because their Heisenberg commutant fails to form a dual pair with an even lattice VOA inside a holomorphic $c = 24$ VOA in the 2-neighbourhood graph ([Gau25, Remark 3.13]), and conjecturing that every nice holomorphic VOSA with $c \le 24$ is strongly graded-local and generates a holomorphic graded-local conformal net ([Gau25, Conjecture 3.14]).

In 2025--2026, for bosonic VOAs, Gui [Gui26a, Gui26b] (arXiv:2001.03095v5, arXiv:2505.03235v3) developed categorical extensions and comparison theorems for strongly rational bosonic VOAs under complete unitarity and strong braiding; Henriques and Tener [HT26] (arXiv:2612.14770v1) characterized integrable bosonic unitary VOAs (VOA-only scope); and OpenAI released an unrefereed preprint dated September 25, 2026 together with a Lean 4 formalization [OAI26] (GitHub repository `openai/math`, audited at commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}). **Important attribution distinction:** OpenAI's paper [OAI26] (Theorem 1.1, Theorem 3.1, Corollary 3.4, and Theorem 8.1), its scope file `lean/docs/280.md`, and its comparator challenge \nolinkurl{ComparatorChallenges/VertexAlgebraNet.lean} (`theorem main`) all assume a **strongly rational** bosonic VOA (`IsStronglyRational`). They do **not** state a non-rational $C_2$-cofinite theorem in print. However, direct inspection of OpenAI's internal Lean 4 library (\nolinkurl{OAI/RepresentationTheory/VertexAlgebra/}, 143 `.lean` files) shows that three internal lemmas used to prove `source_main_clause_one` (\nolinkurl{MainClauseOne.lean:13-17})---specifically \nolinkurl{ConformalNetContinuation.lean:76} (\nolinkurl{cklwStrongLocal_and_conformalNet}), \nolinkurl{ModuleOptimalEnergy.lean:59} (\nolinkurl{optimal_quasiPrimary_energyBound}), and \nolinkurl{ModuleCurrentEnergy.lean:16} (\nolinkurl{current_linear_energyBound})---actually depend only on `hc : A.toVertexAlgebra.C2Cofinite` for a CFT-type unitary bosonic VOA `A` and apply to arbitrary unitary grading-restricted modules with real-shifted energy bands `EnergyBand` ($\{t \in \mathbb{R} : 0 \le t < 1\}$, \nolinkurl{ModuleBands.lean:10}). Because `ComparatorChallenges/VertexAlgebraNet.lean` certifies only `main` (which requires `IsStronglyRational`), and because the module structures \nolinkurl{GradingRestrictedModule} and \nolinkurl{GradingRestrictedModule.UnitaryStructure} (\nolinkurl{ModuleEnergyModel.lean:12,61}) sit outside `VertexAlgebraNet.lean`, these three $C_2$-only lemmas are **uncertified internal Lean 4 lemmas** rather than results stated in [OAI26] or vetted by the comparator. We audit their definitions against the standard literature and report our independent Lean `v4.34.1` `leanchecker` and `#print axioms` verification in Section 4.1 (archived in `lean_audit/`). Regardless, `openai/math` is exclusively bosonic: it contains no theorems on VOSAs, half-integer conformal weights, Klein twists, or graded-local conformal nets.

**Scope of contribution and methods credited.** For **strongly rational** VOSAs (where $V_{\bar 0}$ is strongly rational), the bosonic strong-locality and module-energy inputs appear directly in OpenAI's preprint [OAI26, Theorems 1.1 and 3.1, Corollary 3.4], and for the 59 remaining $c = 24$ nice holomorphic VOSAs of Corollary 2, strong graded-locality also follows directly by combining [OAI26, Theorems 1.1 and 8.1] with [Gau25, Lemma 2.39] without using Theorem 1's $C_2$-only extension. The primary advance of Theorem 1 beyond the strongly rational case is removing rationality altogether to all simple CFT-type $C_2$-cofinite unitary VOSAs, conditional on the three audited internal bosonic Lean 4 lemmas in `openai/math` (which we cite as external inputs and do not claim as our own results). Our VOSA proof combines three components: (1) an explicit three-step self-contained superalgebra adaptation of Miyamoto's cyclic-orbifold $C_2$-cofiniteness method [Miy13, Miy15] to the $\mathbb{Z}/2$-parity orbifold $V_{\bar 0} \subset V$ without assuming rationality (noting [DNR21, arXiv:2001.00365v1, Section 4] for the regular-case remark), including the explicit $m = 2$ proof omitted in [Miy13, Lemma 3]; (2) fermionic anticommutator positivity in a Hermitian odd quasi-primary basis fed into the bosonic $C_2$-cofinite module-energy lemmas on $M = V = V_{\bar 0} \oplus V_{\bar 1}$; and (3) a half-integer, exponentially flat-bump, integer-power adaptation of the Carpi--Tanimoto--Weiner global-to-local and Driessler--Fröhlich argument [CTW22, CTW23] on fixed intervals avoiding $z = -1$, closed via the quasi-primary generation theorem [CGH26, Theorem 6.4].

**Prior-work search statement.** We found no earlier proof of strong graded-locality for all simple CFT-type $C_2$-cofinite unitary VOSAs, nor an earlier direct analytic proof of strong graded-locality for the 59 glueing-type-III nice holomorphic $c = 24$ VOSAs with trivial weight-$\tfrac{1}{2}$ subspace. On 2026-12-13, we searched arXiv (topic queries and author sweeps across Carpi, Gaudio, Hillier, Tanimoto, Weiner, Gui, Henriques, Tener, Miyamoto, Carnahan, McRae, Dong--Ng--Ren, and Dong--Ren--Yang), OpenAlex (including citation sweeps of [CGH26] and [CKLW18]), Zenodo, Hexagon Math, Palomar, GitHub (including direct inspection of all 779 preprints and the 143-file `VertexAlgebra` Lean library in `openai/math` at commit `0a7d702ba`, plus `google-deepmind/formal-conjectures` and related repositories), and the web; the full dated search log (\nolinkurl{PRIOR_WORK_SWEEP_2026-12-13.md}) is archived with this preprint. This is not a claim of priority.

# 2. Conventions and main results

We adopt the conventions of Carpi, Gaudio, and Hillier [CGH26, Sections 3--4] (arXiv:2304.14263v3). Let $V = V_{\bar 0} \oplus V_{\bar 1}$ with $L_0$-grading $V = \bigoplus_{n \in \frac{1}{2}\mathbb{Z}_{\ge 0}} V_n$ be a simple, CFT-type ($V_0 = \mathbb{C}\Omega$) unitary vertex operator superalgebra with vacuum $\Omega$, conformal vector $\nu \in (V_{\bar 0})_2$, central charge $c \in \mathbb{R}_{\ge 0}$, grading operator $L_0$, finite-dimensional weight spaces $\dim V_n < \infty$, parity automorphism $\Gamma_V|_{V_{\bar 0}} = +\mathrm{id}$ and $\Gamma_V|_{V_{\bar 1}} = -\mathrm{id}$, invariant positive-definite scalar product $(\cdot \mid \cdot)$ (antilinear in the first argument, linear in the second, matching both [CGH26] and Mathlib's complex `InnerProductSpace`), and antilinear PCT involution $\theta$. Write $p(a) \in \{0, 1\}$ for the parity of a homogeneous vector $a \in V_{\bar 0} \cup V_{\bar 1}$.

For homogeneous $a \in V_{d_a}$ ($d_a \in \frac{1}{2}\mathbb{Z}_{\ge 0}$), we write both the algebraic mode expansion and the physical mode expansion:
$$
Y(a, z) = \sum_{n \in \mathbb{Z}} a_{(n)} z^{-n-1} = \sum_{r \in \mathbb{Z} - p(a)/2} a_r z^{-r - d_a}, \qquad a_r := a_{(r + d_a - 1)}.
$$
Thus $a_r V_h \subseteq V_{h-r}$ and $a_{(n)} V_h \subseteq V_{h + d_a - n - 1}$. Invariance of the scalar product ([CGH26, Section 3.1]) states that for homogeneous $a \in V_{d_a}$ and $u, w \in V$,
$$
(a_r u \mid w) = (-1)^{2d_a^2 + d_a} \sum_{l \ge 0} \frac{1}{l!}\bigl(u \mid (\theta L_1^l a)_{-r} w\bigr),
$$
where $(-1)^{2d^2 + d} = (-1)^d$ for $d \in \mathbb{Z}_{\ge 0}$ and $(-1)^{2d^2 + d} = (-1)^{d + 1/2}$ for $d \in \frac{1}{2} + \mathbb{Z}_{\ge 0}$ ([CGH26, Section 3.1]). A homogeneous vector $a$ is *quasi-primary* if $L_1 a = 0$ and *primary* if $L_n a = 0$ for all $n \ge 1$; we call a quasi-primary $a \in V_d$ *Hermitian* if $a_r^* = +a_{-r}$ on $V$, that is, $(-1)^{2d^2 + d}\theta(a) = a$.

Let $\mathcal{H}$ be the Hilbert-space completion of $(V, (\cdot \mid \cdot))$, $\Gamma$ the unitary extension of $\Gamma_V$ to $\mathcal{H}$, and $Z := \frac{1 - i\Gamma}{1 - i}$ the unitary Klein twist, which satisfies $Z^2 = \Gamma$, $Z^* = \Gamma Z = Z\Gamma$, $[Z, L_0] = 0$, $Z A Z^* = A$ for even operators $A$, and $Z A Z^* = -i\Gamma A$ for odd operators $A$. Denote by $\mathcal{H}^\infty := \bigcap_{k \ge 1} \operatorname{Dom}(L_0^k)$ the common space of smooth vectors of $L_0$. For $C_\chi^\infty(S^1) := \{g \in C^\infty(\mathbb{R}, \mathbb{C}) : g(x + 2\pi) = -g(x)\}$ (identified with antiperiodic smooth functions on $S^1$ via $z = e^{ix}$ for $x \in (-\pi, \pi]$, [CGH26, Section 4.1]), an energy-bounded unitary VOSA defines closed smeared fields $Y(a, f)$ ($a \in V_{\bar 0}$, $f \in C^\infty(S^1)$) and $Y(b, g)$ ($b \in V_{\bar 1}$, $g \in C_\chi^\infty(S^1)$) having $\mathcal{H}^\infty$ as a common invariant core ([CGH26, Lemma 4.11 and Proposition 4.13]). For a proper open interval $I \in \mathcal{J}$ of $S^1$ with complementary open interval $I' := (S^1 \setminus I)^\circ$ and a subset $\mathcal{F} \subseteq V_{\bar 0} \cup V_{\bar 1}$, $\mathcal{A}_{\mathcal{F}}(I)$ denotes the von Neumann algebra generated by all closed operators $Y(a, f)$ with $a \in \mathcal{F}$ and $\operatorname{supp}(f) \subset I$ ([CGH26, Definition 4.15]), and $\mathcal{A}_V(I) := \mathcal{A}_{V_{\bar 0} \cup V_{\bar 1}}(I)$. The VOSA $V$ is *strongly graded-local* if it is energy-bounded and $\mathcal{A}_V(I') \subseteq Z\mathcal{A}_V(I)'Z^*$ for all $I \in \mathcal{J}$ ([CGH26, Definition 4.27]). Finally, $V$ is *$C_2$-cofinite* if $C_2(V) := \operatorname{span}\{u_{(-2)}v : u, v \in V\}$ has finite codimension in $V$; for a $V_{\bar 0}$-module $M$, $C_2(M) := \operatorname{span}\{u_{(-2)}w : u \in V_{\bar 0}, w \in M\}$.

**Theorem 1 (Strong graded-locality and graded-local conformal nets for simple CFT-type $C_2$-cofinite unitary VOSAs).** Let $V = V_{\bar 0} \oplus V_{\bar 1}$ be a simple, CFT-type, $C_2$-cofinite unitary vertex operator superalgebra.

1. If $V_{\bar 1} \ne 0$, then $V_{\bar 0}$ is a simple CFT-type $C_2$-cofinite unitary VOA and $V_{\bar 1}$ is an irreducible $C_2$-cofinite unitary $V_{\bar 0}$-module (without assuming rationality of $V$ or $V_{\bar 0}$).
2. Every Hermitian odd quasi-primary vector $b \in (V_{\bar 1})_d$ ($b_r^* = +b_{-r}$) of conformal weight $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 0}$ satisfies energy bounds of order $0$ (bounded: $\|b_r \xi\| \le \|b\|\|\xi\|$) when $d = \tfrac{1}{2}$, and of order $d - 1$,
   $$
   \|b_r \xi\| \le C_b (1 + |r|)^{d - 1/2} \|(1 + L_0)^{d - 1}\xi\| \qquad \forall r \in \mathbb{Z} - \tfrac{1}{2},\; \forall \xi \in V,
   $$
   for a constant $C_b > 0$ when $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 1}$.
3. $V$ is strongly graded-local and generates a unique (up to isomorphism) irreducible graded-local conformal net $\mathcal{A}_V$ on $S^1$.

*(External dependency note: In the non-rational $C_2$-cofinite case, clauses (2)--(3) import the three internal Lean 4 lemmas \nolinkurl{ConformalNetContinuation.lean:76}, \nolinkurl{ModuleOptimalEnergy.lean:59}, and \nolinkurl{ModuleCurrentEnergy.lean:16} from `openai/math` at commit `0a7d702ba`, which are uncertified by the comparator and are not stated in $C_2$-only form in [OAI26]; see Section 4.1 for a definition-by-definition faithfulness audit and `leanchecker` verification. When $V_{\bar 1} = 0$, clause (3) is directly \nolinkurl{ConformalNetContinuation.lean:76}. When $V_{\bar 0}$ is strongly rational, the bosonic inputs appear directly in [OAI26, Theorems 1.1 and 3.1, Corollary 3.4].)*

**Corollary 2 (Strong graded-locality for nice holomorphic $c \le 24$ unitary VOSAs).** Every unitary nice holomorphic VOSA $V$ with central charge $c \le 24$ and $V_{\bar 1} \ne 0$ is strongly graded-local and generates a holomorphic graded-local conformal net $\mathcal{A}_V$. In particular, combining Theorem 1 with [Gau25, Proposition 3.5 and Theorem 3.6] yields a direct analytic proof of strong graded-locality and holomorphic graded-local conformal nets for all 59 glueing-type-III nice holomorphic $c = 24$ VOSAs with trivial weight-$\tfrac{1}{2}$ subspace left open in [Gau25, Section 1, Theorem 3.10, and Remark 3.13] toward [Gau25, Conjecture 3.14], completing all 969 classified nice holomorphic $c = 24$ VOSAs (968 cases plus $VB^\natural \hat\otimes F$ in [HM24, Theorem 8.3 and Remark 8.4], counted as 969 in [Gau25, Section 1]) modulo hypothetical fake copies of $VB^\natural$ or $VB^\natural \hat\otimes F$ whose unitarity remains open in [Gau25] (any unitary fake copy is likewise strongly graded-local by Theorem 1).

*(Scope and novelty note for Corollary 2: For $c < 24$ (excluding hypothetical fake copies of $VB^\natural$), strong graded-locality and holomorphicity of $\mathcal{A}_V$ were already proved in [Gau25, Corollary 3.11]. For the 59 remaining $c = 24$ cases, $V_{\bar 0}$ is already strongly rational via the 2-neighbourhood graph [HM24, Theorem 8.3 and Remark 8.4; Gau25, Proposition 3.2], so strong graded-locality also follows directly by combining OpenAI's published strongly rational bosonic theorem [OAI26, Theorems 1.1 and 8.1] with [Gau25, Lemma 2.39] without needing the $C_2$-only extension of Theorem 1; Theorem 1 gives an independent direct analytic proof bypassing categorical braiding and simple-current extensions.)*

**Corollary 3 (Complete rationality under strong rationality of $V_{\bar 0}$).** Let $V = V_{\bar 0} \oplus V_{\bar 1}$ be a simple CFT-type unitary VOSA whose even subalgebra $V_{\bar 0}$ is strongly rational (equivalently, $V$ is a strongly rational unitary VOSA by [HM24, Propositions 2.4 and 2.6] and [CG25, Remark 4.2]). Then $V$ is $C_2$-cofinite and strongly graded-local, and the irreducible graded-local conformal net $\mathcal{A}_V$ generated by $V$ is completely rational.

**Remark (Role of the strong-rationality hypothesis in Corollary 3).** By [HM24, Propositions 2.4 and 2.6] (where the proof of [HM24, Proposition 2.4] cites [DNR21, arXiv:2001.00365v1, Section 4; DRY22; Miy15; CM16]) and [CG25, Remark 4.2] (which combines [HM24, Propositions 2.4 and 2.6] with simple-current theory), a simple CFT-type VOSA $V$ is strongly rational if and only if its even subalgebra $V_{\bar 0}$ is strongly rational. As noted in [HM24, Section 2.3], stating strong rationality directly on $V_{\bar 0}$ avoids needing to appeal to the orbifold regularity machinery of [Miy15, CM16] in the superalgebra direction; it also means that Corollary 3 (and Corollary 2) depend only on OpenAI's published strongly rational bosonic results [OAI26, Theorems 1.1 and 3.1, Corollary 3.4], rather than on the uncertified non-rational $C_2$-only weakening of the internal Lean 4 lemmas. Conversely, the main advance of Theorem 1 beyond Corollary 3 is removing rationality altogether to purely $C_2$-cofinite unitary VOSAs.

Theorem 1 rests on three propositions corresponding to the three structural stages of the proof.

**Proposition 4 ($C_2$-cofiniteness of $V_{\bar 1}$ and $V_{\bar 0}$ without rationality).** Let $V = V_{\bar 0} \oplus V_{\bar 1}$ be a simple, CFT-type, $C_2$-cofinite VOSA with $V_{\bar 1} \ne 0$ (unitarity and rationality are not assumed). Then $V_{\bar 1}$ is $C_2$-cofinite as a $V_{\bar 0}$-module, and $V_{\bar 0}$ is a simple CFT-type $C_2$-cofinite VOA.

**Proposition 5 (Hermitian odd quasi-primary basis and order-$(d-1)$ fermionic energy bounds).** Let $V = V_{\bar 0} \oplus V_{\bar 1}$ be a simple, CFT-type, $C_2$-cofinite unitary VOSA with $V_{\bar 1} \ne 0$. For every $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 0}$, the map $\alpha_d := (-1)^{2d^2 + d}\theta$ is an antilinear involution on $(V_{\bar 1})_d \cap \ker L_1$, so $(V_{\bar 1})_d \cap \ker L_1$ is spanned by Hermitian odd quasi-primaries ($b_r^* = +b_{-r}$). Every such $b$ satisfies $\|b_r \xi\| \le \|b\|\|\xi\|$ for $d = \tfrac{1}{2}$ (order $0$) and $\|b_r \xi\| \le C_b (1 + |r|)^{d - 1/2}\|(1 + L_0)^{d-1}\xi\|$ for $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 1}$ (order $d - 1$).

**Remark (Sharpness of the energy order $d - 1$).** For $d = \tfrac{1}{2}$, order $0$ is trivially sharp for any nonzero $b$. For $d = \tfrac{3}{2}$, both in any unitary $N = 1$ super-Virasoro VOSA ($\{G_r, G_{-r}\} = 2L_0 + \frac{c}{3}(r^2 - \frac{1}{4})$) and for the 3-fermion primary $b = i\psi^1_{(-1)}\psi^2_{(-1)}\psi^3_{(-1)}\Omega$ (where direct Fock-space computation in `verify/stress.py` gives $\sup_{\xi \in V_h, \|\xi\|=1}\|b_{1/2}\xi\|^2 = 2h - 1$ for $h \in \{2, \tfrac{5}{2}, \dots, 7\}$), the energy exponent $\tfrac{1}{2} = d - 1$ cannot be lowered. For general $d \ge \tfrac{5}{2}$, $d - 1$ is the threshold energy order needed for the global-to-local estimate of Proposition 6 (analogous to the bosonic optimal order $d - 1$ in [CTW22, Proposition 3.2] and [OAI26, Theorem 3.1] in the strongly rational case).

**Proposition 6 (Strong graded-locality across all minimal odd weights $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 0}$).** Let $V = V_{\bar 0} \oplus V_{\bar 1}$ be a simple, CFT-type, $C_2$-cofinite unitary VOSA with $V_{\bar 1} \ne 0$, let $d := \min\{n \in \tfrac{1}{2} + \mathbb{Z}_{\ge 0} : V_n \ne 0\}$, and let $b \in (V_{\bar 1})_d$ be a nonzero Hermitian odd primary vector. Then $V$ is strongly graded-local in all three regimes $d = \tfrac{1}{2}$, $d = \tfrac{3}{2}$, and $d \in \tfrac{5}{2} + \mathbb{Z}_{\ge 0}$.

**Computational result 7 (Auxiliary symbolic, algebraic, and Fock-space verification).** The companion scripts `verify/verify.py` and `verify/stress.py` verify finite-dimensional algebraic, symbolic, Fock-space, quadrature, and asymptotic ingredients of Propositions 4--6 under bare `python3` with assertions enabled (refusing `python3 -O`): exact rational adjoint signs and involutions $\alpha_d^2 = +\mathrm{id}$ for 6 weights $d = \tfrac{1}{2}..\tfrac{11}{2}$ in `verify.py` and extended to 11 weights $d = \tfrac{1}{2}..\tfrac{21}{2}$ in `stress.py`; CAR norm positivity and the Klein twist $Z A_2 Z^* = -i\Gamma A_2$ across two independent Fock-space realizations (8-dimensional bitmask in `verify.py` and 16-dimensional Jordan--Wigner Pauli tensor-product in `stress.py`); algebraic consistency checks of $N = 1$ super-Virasoro Borcherds relations ($c \in \{\tfrac{7}{10}, \tfrac{3}{2}, 12\}$) and Borcherds energy-order exponent arithmetic (`verify.py` Checks 2B--2C); direct actual-VOSA Fock-space operator-norm tests of Proposition 5 in `stress.py` on $F^{\otimes 3}$ ($b = i\psi^1\psi^2\psi^3$, $d = \tfrac{3}{2}$, exact $\sup_{\xi \in V_h, \|\xi\|=1}\|b_{1/2}\xi\|^2 = 2h - 1$ for $h = 2, \tfrac{5}{2}, \dots, 7$) and $F^{\otimes 5}$ ($b = \psi^1\cdots\psi^5$, $d = \tfrac{5}{2}$, up to $h = 5$, $\dim V_5 = 465$: maximum ratios $\|b_r|_{V_h}\|^2 / (1+h)^3$ equal $0.27928 < 0.30$ for $r = \tfrac{1}{2}$, $0.20134 < 0.25$ for $r = \tfrac{3}{2}$, and $0.40134 < 0.45$ for $r = -\tfrac{1}{2}$), verifying exact Hermitian adjoints and anticommutator positivity directly on Fock-space matrices; symbolic equivalence of the Faà di Bruno expansion against `sympy.diff` ($s \in \{\tfrac{3}{2}, \tfrac{5}{2}\}$, $k = 1..6$) together with cancellation-free numerical decay down to $\varepsilon = 10^{-12}$ (reaching $7.34 \times 10^{-6} < 10^{-4}$ at $k = 5$ and $8.48 \times 10^{-3} < 2 \times 10^{-2}$ at $k = 6$ for $s = \tfrac{3}{2}$); asymmetric $\tau_n$ containment and uniform $z = -1$ cutoff across 10 configurations verified independently by `scipy.integrate.quad` and composite $12 \times 128$-point Gauss--Legendre quadrature (maximum relative discrepancy $6.31 \times 10^{-16} < 10^{-10}$); flat-bump difference spanning $g = f_2^{d-1} - f_1^{d-1}$ on $I = (0, \pi)$ and $I' = (-\pi, 0)$ for $d \in \{\tfrac{5}{2}, \tfrac{7}{2}, \tfrac{9}{2}\}$ (maximum reconstruction error $< 10^{-14}$); exact symbolic verification of Proposition 4's parity-flip Borcherds sign/index identities, Miyamoto unimodularity $\det A(x) = (-1)^{Q N'} \in \{\pm 1\}$ in $\mathbb{Q}[x]$ across 24 matrices ($Q = 1..6$) via `Matrix.det()` and independently across 32 matrices ($Q = 1..8$) via explicit Pascal row elimination matching the stage-by-stage induction formula $A^{(s)}(x)$, and $m = 2$ Cauchy-kernel expansions plus Driessler--Fröhlich spectral domination; 3 boundary checks; and 10 adversarial mutations all asserted to fail (including polynomial-zero divergence $\partial_x^8[(x^4 + \varepsilon)^{3/2}]|_{x=0} = 15120/\sqrt{\varepsilon}$ and `python3 -O` refusal). These scripts are auxiliary checks; they do not mechanically verify the infinite-dimensional paper proofs of Theorem 1 and Propositions 4--6.

# 3. Proofs

## 3.1 Proof of Proposition 4 ($C_2$-cofiniteness of $V_{\bar 1}$ and $V_{\bar 0}$ without rationality)

Proposition 4 is an explicit, self-contained three-step superalgebra adaptation of Miyamoto's cyclic-orbifold $C_2$-cofiniteness method [Miy15, Sections 3--4] and intertwining-operator reduction [Miy13, Section 2, Lemma 3] to the $\mathbb{Z}/2$-parity orbifold $V_{\bar 0} \subset V$, without assuming rationality or unitarity. (In the regular case, the regularity of $V_{\bar 0}$ from regularity of $V$ was already remarked via [Miy15, CM16] in [DNR21, arXiv:2001.00365v1, Section 4]; see also [HM24, Proposition 2.4].) Because the parity group has order $p = 2$, the odd component of $C_2(V)$ already equals $(V_{\bar 1})_{(-2)}V_{\bar 0} + (V_{\bar 0})_{(-2)}V_{\bar 1}$, which bypasses the weak-module $L_0$-finiteness and contragredient truncation step needed for general prime $p \ge 3$ in [Miy15, Section 2].

**Step 1 (Simplicity, irreducibility, and surjectivity of $\mathcal{Y} := Y|_{V_{\bar 1} \otimes V_{\bar 1}}$).** By [CGH26, Example 3.4] (\nolinkurl{ex:even_simple_odd_irreducible}), simplicity of the VOSA $V$ implies that $V_{\bar 0}$ is a simple CFT-type VOA and $V_{\bar 1} = \bigoplus_{n \in \mathbb{N}} (V_{\bar 1})_{h_0 + n}$ (with $h_0 \in \tfrac{1}{2} + \mathbb{Z}_{\ge 0}$) is an irreducible $\mathbb{N}$-gradable $V_{\bar 0}$-module. Consider the subspace
$$
J := \operatorname{span}\{u_{(m)} w : u, w \in V_{\bar 1},\; m \in \mathbb{Z}\} \oplus V_{\bar 1} \subseteq V.
$$
Because $V_{\bar 1} \ne 0$, $J$ is nonzero. For any $a \in V_{\bar 0}$, $u, w \in V_{\bar 1}$, and $r, m \in \mathbb{Z}$, the Borcherds commutator formula [CGH26, Section 3.1] gives
$$
a_{(r)}(u_{(m)}w) = u_{(m)}(a_{(r)}w) + \sum_{j \ge 0}\binom{r}{j}(a_{(j)}u)_{(r+m-j)}w \in J,
$$
since $a_{(r)}w, a_{(j)}u \in V_{\bar 1}$; and for $a \in V_{\bar 1}$, $a_{(r)}(u_{(m)}w) \in V_{\bar 1} \subseteq J$, while $a_{(r)} V_{\bar 1} \subseteq J$ by definition of $J$. Thus $J$ is a left ideal of $V$, and in particular is closed under $L_{-1} = \nu_{(0)}$. By VOSA skew-symmetry $Y(x, z)y = (-1)^{p(x)p(y)} e^{zL_{-1}} Y(y, -z)x$ ([CGH26, Section 3.1]), every $L_{-1}$-invariant left ideal is a two-sided ideal. Simplicity of $V$ forces $J = V$, hence
$$
V_{\bar 0} = \operatorname{span}\{u_{(m)}w : u, w \in V_{\bar 1},\; m \in \mathbb{Z}\}.
$$
For $v \in V_{\bar 0}$ ($p(v) = 0$) and $u, w \in V_{\bar 1}$, the super-sign $(-1)^{p(v)p(u)}$ in the VOSA Jacobi identity equals $+1$, so $\mathcal{Y} := Y|_{V_{\bar 1} \otimes V_{\bar 1}} \in I\binom{V_{\bar 0}}{V_{\bar 1}\; V_{\bar 1}}$ is a surjective bosonic $V_{\bar 0}$-intertwining operator taking values in $V_{\bar 0}((z))$ (integer powers of $z$, since all $u_{(m)}w$ lie in $V_{\bar 0}$).

**Step 2 ($V_{\bar 1}$ is $C_2$-cofinite as a $V_{\bar 0}$-module; superalgebra adaptation of [Miy15, Sections 3--4] at $p = 2$).** Because $V = V_{\bar 0} \oplus V_{\bar 1}$ is $\mathbb{Z}/2$-graded, every generator $a_{(-2)}b$ ($a, b \in V_{\bar 0} \cup V_{\bar 1}$) of $C_2(V)$ is homogeneous of parity $p(a) + p(b) \bmod 2$. Consequently $C_2(V) = C_2(V)_{\bar 0} \oplus C_2(V)_{\bar 1}$, where the odd component is precisely
$$
C_2(V)_{\bar 1} = C_2(V) \cap V_{\bar 1} = \operatorname{span}\{a_{(-2)}u : a \in V_{\bar 1},\; u \in V_{\bar 0}\} + \operatorname{span}\{u_{(-2)}a : u \in V_{\bar 0},\; a \in V_{\bar 1}\}.
$$
Since $V_{\bar 1}/C_2(V)_{\bar 1} \hookrightarrow V/C_2(V)$ is a linear subspace of the finite-dimensional quotient $V/C_2(V)$, there exists a finite-dimensional homogeneous subspace $P \subseteq V_{\bar 1}$ such that
$$
V_{\bar 1} = (V_{\bar 1})_{(-2)}V_{\bar 0} + (V_{\bar 0})_{(-2)}V_{\bar 1} + P.
$$
By skew-symmetry between $a \in V_{\bar 1}$ and $u \in V_{\bar 0}$, whose super-sign is $(-1)^{1 \cdot 0} = +1$, we have
$$
a_{(-2)}u = -u_{(-2)}a - \sum_{j \ge 1}\frac{(-1)^j}{j!} L_{-1}^j (u_{(-2+j)}a).
$$
Notice that $L_{-1}(C_2(V_{\bar 1})) \subseteq C_2(V_{\bar 1})$ because $L_{-1}(v_{(-2)}b) = (L_{-1}v)_{(-2)}b + v_{(-2)}(L_{-1}b)$, and for every homogeneous $a \in V_{\bar 1}$, $u \in V_{\bar 0}$, and $j \ge 1$, the term $u_{(-2+j)}a \in V_{\bar 1}$ has conformal weight $\mathrm{wt}(a_{(-2)}u) - j < \mathrm{wt}(a_{(-2)}u)$. Induction on conformal weight therefore yields $V_{\bar 1} = C_2(V_{\bar 1}) + \mathbb{C}[L_{-1}]P$ (as in [Miy15, Proposition 7]), so $V_{\bar 1}/C_2(V_{\bar 1})$ is a finitely generated $\mathbb{C}[L_{-1}]$-module.

Suppose for contradiction that $\dim(V_{\bar 1}/C_2(V_{\bar 1})) = \infty$. Let $T \subseteq V_{\bar 1}$ be the preimage of the $L_{-1}$-torsion submodule of $V_{\bar 1}/C_2(V_{\bar 1})$, so
$$
V_{\bar 1} = \Bigl(\bigoplus_{i=1}^t \mathbb{C}[L_{-1}]\alpha^i\Bigr) \oplus T \qquad (t \ge 1),
$$
with homogeneous free generators $\alpha^i$. Choose $\alpha := \alpha^1$ of minimal conformal weight among all elements of $V_{\bar 1} \setminus T$, and set $\widehat{T} := T + \bigoplus_{i=2}^t \mathbb{C}[L_{-1}]\alpha^i$. Write $\equiv$ for congruence modulo $\widehat{T}$. Since $\frac{1}{m!} L_{-1}^m \alpha = \alpha_{(-1-m)}\Omega$ ($m \in \mathbb{N}$), for any homogeneous $a, b \in V$ of opposite parities, set the integer $M(a, b) := \mathrm{wt}(a) + \mathrm{wt}(b) - \mathrm{wt}(\alpha) \in \mathbb{Z}$ (the sum of an integer and a half-integer minus a half-integer). For $x \in \mathbb{Z}$, $a_{(-x+M(a,b)-1)}b$ has weight $\mathrm{wt}(\alpha) + x$; when $x < 0$ its weight is strictly less than $\mathrm{wt}(\alpha)$, forcing $a_{(-x+M(a,b)-1)}b \in \widehat{T}$. Thus each opposite-parity pair $(a, b)$ defines a function $f \in \operatorname{Map}(\mathbb{N}, \mathbb{C})$ (extended by $0$ on $\mathbb{Z}_{<0}$) via
$$
a_{(-x+M(a,b)-1)}b \equiv f(x)\,\alpha_{(-x-1)}\Omega \pmod{\widehat{T}} \qquad (x \in \mathbb{N}).
$$
Define the two spaces of coefficient functions
$$
\mathcal{F}_0 := \operatorname{span}\{f : a \in V_{\bar 0},\; b \in V_{\bar 1}\}, \qquad \mathcal{F}_1 := \operatorname{span}\{f : a \in V_{\bar 1},\; b \in V_{\bar 0}\}.
$$

- *$\mathbb{C}[x]$-invariance ([Miy15, Lemma 8]):* Replacing $a$ by $L_{-1}a$ increases $M(a, b)$ by $1$ and gives $(L_{-1}a)_{(-x+M(a,b))}b = (x - M(a,b))a_{(-x+M(a,b)-1)}b$, so $x f(x) \in \mathcal{F}_k$ for $k = 0, 1$.
- *Finite support of $\mathcal{F}_0$ ([Miy15, Lemma 9]):* If $a \in V_{\bar 0}$ and $b \in V_{\bar 1}$, then $-x + M(a, b) - 1 \le -2$ whenever $x \ge M(a, b) + 1$, putting $a_{(-x+M(a,b)-1)}b \in C_2(V_{\bar 1}) \subseteq \widehat{T}$, so $f(x) = 0$ for all $x \ge M(a, b) + 1$.
- *Skew-symmetry $\mathcal{F}_1 = S(\mathcal{F}_0)$ ([Miy15, Lemmas 11--12]):* Define involutions $(Sf)(n) := (-1)^n \sum_{k=0}^n \binom{n}{k}(-1)^k f(n-k)$ and $(Tf)(n) := (-1)^n f(n)$ on $\operatorname{Map}(\mathbb{N}, \mathbb{C})$. Because $a \in V_{\bar 0}$ and $b \in V_{\bar 1}$ have super-sign $(-1)^{0 \cdot 1} = +1$, skew-symmetry gives
  $$
  b_{(-x+M-1)}a = (-1)^{x+M}\sum_{k=0}^x \frac{(-1)^k}{k!} L_{-1}^k a_{(-(x-k)+M-1)}b \equiv (-1)^M (Sf)(x)\,\alpha_{(-x-1)}\Omega,
  $$
  hence $\mathcal{F}_1 = S(\mathcal{F}_0)$. Since every $g \in \mathcal{F}_0$ has finite support $Q_g \subseteq \mathbb{N}$,
  $$
  (Sg)(x) = \sum_{k \in Q_g} \frac{(-1)^k g(k)}{k!} x(x-1)\cdots(x-k+1)
  $$
  is the restriction of a polynomial in $\mathbb{C}[x]$ to $\mathbb{N}$. Thus every $f \in \mathcal{F}_1$ is a polynomial on $\mathbb{N}$.
- *Parity-flip invariance $T(\mathcal{F}_1) = \mathcal{F}_1$ (explicit superalgebra sign and index derivation of [Miy15, Section 4]):* Take homogeneous $u, v, \xi \in V_{\bar 1}$ (so $p(u) = p(v) = 1$ and $(-1)^{p(u)p(v)} = -1$) and $m \in \mathbb{Z}$ with $u_{(m)}\xi \ne 0$. Define the exact integers
  $$
  N' := \mathrm{wt}(u) + \mathrm{wt}(v) + \mathrm{wt}(\xi) - \mathrm{wt}(\alpha) \in \mathbb{Z}, \qquad Q := \mathrm{wt}(u) + \mathrm{wt}(\xi) - m \in \mathbb{Z}_{\ge 1}
  $$
  (note $N'$ is a sum of three half-integers minus a half-integer, and $\mathrm{wt}(u_{(m+j)}\xi) = Q - 1 - j$ is nonnegative at $j = 0$ since $u_{(m)}\xi \ne 0$, and negative for every $j \ge Q$, forcing $u_{(m+j)}\xi = 0$ for all $j \ge Q$). Recall the VOSA Borcherds identity [CGH26, Section 3.1] for homogeneous $u, v, \xi$ and integers $m, n, r \in \mathbb{Z}$:
  $$
  \sum_{i \ge 0} \binom{m}{i} \bigl(u_{(r+i)} v\bigr)_{(m+n-i)}\xi = \sum_{j \ge 0} (-1)^j \binom{r}{j} \Bigl(u_{(m+r-j)} v_{(n+j)}\xi - (-1)^{r + p(u)p(v)} v_{(r+n-j)} u_{(m+j)}\xi\Bigr).
  $$
  For each $h \in \{0, \dots, Q - 1\}$ and $x \in \mathbb{N}$, substitute $n := -m - 2 - h$ and $r := -x + N' + h$:
  1. *Left-hand side:* Since $m + n - i = -2 - h - i \le -2$ and $u_{(r+i)}v \in V_{\bar 0}$, every summand $(u_{(r+i)}v)_{(-2-h-i)}\xi = \frac{1}{(h+i+1)!}(L_{-1}^{h+i}(u_{(r+i)}v))_{(-2)}\xi$ belongs to $C_2(V_{\bar 1}) \subseteq \widehat{T}$. Hence $\mathrm{LHS} \equiv 0 \pmod{\widehat{T}}$.
  2. *First sum on the right-hand side:* Set $w_{h, j} := v_{(-m - 2 - h + j)}\xi \in V_{\bar 0}$, whose weight is $\mathrm{wt}(w_{h,j}) = \mathrm{wt}(v) + \mathrm{wt}(\xi) + m + h + 1 - j$ (vanishing for $j > J_h := \mathrm{wt}(v) + \mathrm{wt}(\xi) + m + h + 1$, independent of $x$). Its mode shift satisfies
     $$
     -x + M(u, w_{h,j}) - 1 = -x + \bigl(\mathrm{wt}(u) + \mathrm{wt}(w_{h,j}) - \mathrm{wt}(\alpha)\bigr) - 1 = -x + N' + m + h - j = m + r - j.
     $$
     Letting $f_{h, j} \in \mathcal{F}_1$ be the coefficient function of $(u, w_{h, j}) \in V_{\bar 1} \times V_{\bar 0}$, the first sum is congruent modulo $\widehat{T}$ to $F_h(x)\,\alpha_{(-x-1)}\Omega$, where
     $$
     F_h(x) := \sum_{j = 0}^{J_h} (-1)^j \binom{-x + N' + h}{j} f_{h, j}(x) \in \mathcal{F}_1
     $$
     by $\mathbb{C}[x]$-invariance of $\mathcal{F}_1$.
  3. *Second sum on the right-hand side:* Because $p(u)p(v) = 1$, the sign factor of the $j$-th summand simplifies identically for all $x, j, h, N' \in \mathbb{Z}$ to
     $$
     -(-1)^j (-1)^{(-x + N' + h) + 1} = +(-1)^{-x + N' + h + j} = (-1)^x \cdot (-1)^{h + j + N'} = (-1)^x \cdot (-1)^{h - j + N'},
     $$
     using $-(-1)^1 = +1$, $(-1)^{-x} = (-1)^x$, and $(-1)^j = (-1)^{-j}$. Set $y_j := u_{(m+j)}\xi \in V_{\bar 0}$ ($0 \le j \le Q - 1$, with $y_j = 0$ for $j \ge Q$). Since $\mathrm{wt}(y_j) = \mathrm{wt}(u) + \mathrm{wt}(\xi) - m - j - 1$, its mode shift satisfies
     $$
     -x + M(v, y_j) - 1 = -x + \bigl(\mathrm{wt}(v) + \mathrm{wt}(y_j) - \mathrm{wt}(\alpha)\bigr) - 1 = -x + N' - m - j - 2 = r + n - j.
     $$
     Letting $g_j \in \mathcal{F}_1$ be the coefficient function of $(v, y_j) \in V_{\bar 1} \times V_{\bar 0}$ ($0 \le j \le Q - 1$) and comparing coefficients of $\alpha_{(-x-1)}\Omega \pmod{\widehat{T}}$ gives the exact $Q \times Q$ linear system over $\operatorname{Map}(\mathbb{N}, \mathbb{C})$:
     $$
     \sum_{j=0}^{Q-1} A(x)_{h, j}\,\bigl((-1)^x g_j(x)\bigr) = -F_h(x) \qquad (0 \le h \le Q - 1),
     $$
     where $A(x) \in M_Q(\mathbb{C}[x])$ has entries
     $$
     A(x)_{h, j} := (-1)^{h + j + N'} \binom{-x + N' + h}{j} = (-1)^{h - j + N'} \binom{-x + N' + h}{j}.
     $$
  4. *Unimodularity of $A(x)$ by Pascal row elimination:* Set $A^{(0)}(x) := A(x)$. For stages $s = 1, \dots, Q - 1$, form $A^{(s)}(x)$ from $A^{(s-1)}(x)$ by the unit-determinant elementary row operations $\mathrm{row}_h \leftarrow \mathrm{row}_h + \mathrm{row}_{h-1}$ applied in descending order $h = Q - 1, Q - 2, \dots, s$. By induction on $s \in \{0, \dots, Q - 1\}$, every row $h \ge s$ satisfies
     $$
     A^{(s)}(x)_{h, j} = \begin{cases} 0 & (0 \le j < s), \\ (-1)^{h + j + N'} \binom{-x + N' + h - s}{j - s} & (s \le j \le Q - 1). \end{cases}
     $$
     Indeed, for $s - 1 \to s$ and $h \ge s$: if $j < s - 1$ both entries vanish; if $j = s - 1$, the sum is $(-1)^{h+s-1+N'}(1 - 1) = 0$; and if $j \ge s$, factoring $(-1)^{h+j+N'}$ gives
     $$
     \begin{aligned}
     (-1)^{h + j + N'}\Bigl[\binom{-x + N' + h - s + 1}{j - s + 1} - \binom{-x + N' + h - s}{j - s + 1}\Bigr] \\
     = (-1)^{h + j + N'}\binom{-x + N' + h - s}{j - s}
     \end{aligned}
     $$
     by Pascal's identity. Since row $h$ is frozen after stage $s = h$, $A^{(Q-1)}(x)$ is upper triangular with $(h, h)$ diagonal entry $A^{(h)}(x)_{h, h} = (-1)^{2h + N'}\binom{-x + N'}{0} = (-1)^{N'}$ for all $0 \le h \le Q - 1$. Hence
     $$
     \det A(x) = \det A^{(Q-1)}(x) = (-1)^{Q N'} \in \{\pm 1\} \quad \text{in } \mathbb{C}[x],
     $$
     so $A(x)^{-1} \in M_Q(\mathbb{C}[x])$ has polynomial entries. Solving for the $j = 0$ component gives
     $$
     (T g_0)(x) = (-1)^x g_0(x) = -\sum_{h=0}^{Q-1} \bigl(A(x)^{-1}\bigr)_{0, h} F_h(x) \in \mathcal{F}_1,
     $$
     where $g_0$ is the coefficient function of $(v, u_{(m)}\xi)$. By surjectivity $V_{\bar 0} = \operatorname{span}\{u_{(m)}\xi : u, \xi \in V_{\bar 1},\; m \in \mathbb{Z}\}$ (Step 1), every generator of $\mathcal{F}_1$ lies in $T(\mathcal{F}_1)$; since $T^2 = \mathrm{id}$, $T(\mathcal{F}_1) = \mathcal{F}_1$.
- *Contradiction ($p = 2$):* For every $f \in \mathcal{F}_1$, both $f$ and $g := Tf$ belong to $\mathcal{F}_1$, hence both are polynomials on $\mathbb{N}$ satisfying $g(n) = (-1)^n f(n)$ for all $n \in \mathbb{N}$. Thus $f - g$ vanishes on $2\mathbb{N}$, forcing $f = g$, while $f + g$ vanishes on $2\mathbb{N} + 1$, forcing $f = -g$; hence $f = 0$. Therefore $\mathcal{F}_1 = 0$, so $\mathcal{F}_0 = S(\mathcal{F}_1) = 0$. However, taking $a = \Omega \in V_{\bar 0}$ and $b = \alpha \in V_{\bar 1}$ gives $M(\Omega, \alpha) = \mathrm{wt}(\Omega) + \mathrm{wt}(\alpha) - \mathrm{wt}(\alpha) = 0$ and $\Omega_{(-x-1)}\alpha = \delta_{0, x}\alpha \equiv \delta_{0, x}\alpha_{(-x-1)}\Omega$, yielding the nonzero function $\delta_{0, x} \in \mathcal{F}_0$, a contradiction. Thus $\dim(V_{\bar 1}/C_2(V_{\bar 1})) < \infty$.

**Step 3 ($V_{\bar 0}$ is $C_2$-cofinite; explicit non-circular $m = 2$ proof of [Miy13, Lemma 3]).** Section 2 of Miyamoto [Miy13] (arXiv:1305.3008v1) assumes neither $C_2$-cofiniteness nor rationality of $V_{\bar 0}$, but writes out Lemma 3 only for $m = 1$ ("For $m \ge 2$, the proofs are similar"). We write out the $m = 2$ proof completely for $U = W = V_{\bar 1}$, $T = V_{\bar 0}$, and the surjective bosonic intertwining operator $\mathcal{Y} = Y|_{V_{\bar 1} \otimes V_{\bar 1}} \in I\binom{V_{\bar 0}}{V_{\bar 1}\; V_{\bar 1}}$ from Step 1.

By Step 2, $V_{\bar 1} = C_2(V_{\bar 1}) + E$ where $E = \bigoplus_{k=0}^N (V_{\bar 1})_{h_0 + k}$ is finite-dimensional. Fix a homogeneous basis $\{p^i\}_{i \in I}$ of $E$ (and denote the same basis by $\{q^j\}_{j \in J}$ in the second slot, $|I| = |J|$). Let $V_{\bar 0}' := \bigoplus_{n \ge 0} (V_{\bar 0})_n^*$ be the restricted dual of $V_{\bar 0}$, and let $\theta \in \operatorname{Annih}(C_2(V_{\bar 0})) \cap V_{\bar 0}'$. For homogeneous $p, q \in V_{\bar 1}$, define $F(\theta, p, q; z) := \langle \theta, \mathcal{Y}(p, z)q\rangle$; since $\theta$ has finite weight support and $\mathcal{Y}(p, z)q \in V_{\bar 0}((z))$, every $F(\theta, p, q; z)$ is a Laurent polynomial in $\mathbb{C}[z, z^{-1}]$.

We prove by induction on $\mathrm{wt}(p) + \mathrm{wt}(q)$ that $F(\theta, p, q; z)$ is a $\mathbb{C}[z, z^{-1}]$-linear combination of $\{F(\theta, p^i, q^j; z)\}_{i \in I, j \in J}$ with coefficients independent of $\theta$:

1. *Left reduction:* If $\mathrm{wt}(p) > h_0 + N$, then $p$ is a finite sum of homogeneous elements $v_{(-2)}a$ ($v \in V_{\bar 0}$, $a \in V_{\bar 1}$, $\mathrm{wt}(v) + \mathrm{wt}(a) = \mathrm{wt}(p) - 1$). Multiplying the bosonic Jacobi identity for $\mathcal{Y}$ by $x_0^{-2}$ and taking $\operatorname{Res}_{x_0}\operatorname{Res}_{x_1}$ expands $(x_1 - z)^{-2}$ in $|x_1| > |z|$ as $\sum_{k \ge 0}(k+1) z^k x_1^{-2-k}$ and $-(-1)^{-2}(z - x_1)^{-2}$ in $|z| > |x_1|$ as $-\sum_{k \ge 0}(k+1) z^{-2-k} x_1^k$, giving
   $$
   \mathcal{Y}(v_{(-2)}a, z)q = \sum_{k \ge 0}(k+1)z^k v_{(-2-k)}\mathcal{Y}(a, z)q - \sum_{k \ge 0}(k+1)z^{-2-k}\mathcal{Y}(a, z)v_{(k)}q.
   $$
   Because $v_{(-2-k)} = \frac{1}{(k+1)!}(L_{-1}^k v)_{(-2)}$ maps $V_{\bar 0}$ into $C_2(V_{\bar 0})$, $\theta$ annihilates the first sum, leaving
   $$
   F(\theta, v_{(-2)}a, q; z) = -\sum_{k \ge 0}(k+1)z^{-2-k} F(\theta, a, v_{(k)}q; z),
   $$
   a finite sum (as $v_{(k)}q = 0$ for $k \gg 0$) whose coefficients depend only on $(v, a, q)$ and not on $\theta$, and whose terms satisfy $\mathrm{wt}(a) + \mathrm{wt}(v_{(k)}q) = \mathrm{wt}(v_{(-2)}a) + \mathrm{wt}(q) - (k + 2) \le \mathrm{wt}(p) + \mathrm{wt}(q) - 2$.
2. *Right reduction:* If $\mathrm{wt}(q) > h_0 + N$, write $q$ as a sum of terms $v_{(-2)}b$ ($v \in V_{\bar 0}$, $b \in V_{\bar 1}$). The Borcherds commutator formula $[v_{(-2)}, \mathcal{Y}(p, z)] = \sum_{i \ge 0}\binom{-2}{i} z^{-2-i}\mathcal{Y}(v_{(i)}p, z)$ with $\binom{-2}{i} = (-1)^i(i+1)$ gives
   $$
   \mathcal{Y}(p, z)v_{(-2)}b = v_{(-2)}\mathcal{Y}(p, z)b - \sum_{i \ge 0}(-1)^i(i+1)z^{-2-i}\mathcal{Y}(v_{(i)}p, z)b.
   $$
   Pairing with $\theta$ annihilates $v_{(-2)}\mathcal{Y}(p, z)b \in C_2(V_{\bar 0})$, leaving
   $$
   F(\theta, p, v_{(-2)}b; z) = -\sum_{i \ge 0}(-1)^i(i+1)z^{-2-i} F(\theta, v_{(i)}p, b; z),
   $$
   a finite sum with $\theta$-independent Laurent coefficients lowering total weight by $i + 2 \ge 2$.

Now form the column vector $A_\theta(z) := \bigl(F(\theta, p^i, q^j; z)\bigr)_{i \in I, j \in J} \in \mathbb{C}[z, z^{-1}]^{|I||J|}$. By the $L_{-1}$-derivative property $\frac{d}{dz}\mathcal{Y}(p^i, z) = \mathcal{Y}(L_{-1}p^i, z)$, applying the induction step to each $L_{-1}p^i$ yields a square matrix $B(z) \in M_{|I||J|}(\mathbb{C}[z, z^{-1}])$, independent of $\theta$, such that
$$
\frac{d}{dz} A_\theta(z) = B(z) A_\theta(z) \qquad (z \in \mathbb{C} \setminus \{0\}).
$$
Since $B(z)$ is holomorphic on $\mathbb{C} \setminus \{0\}$, Picard--Lindelöf uniqueness at $z = 1$ implies that if $A_\theta(1) = 0$ then $A_\theta(z) \equiv 0$, hence $F(\theta, p, q; z) \equiv 0$ for all $p, q \in V_{\bar 1}$. By surjectivity of $\mathcal{Y}$ (Step 1), $\theta$ vanishes on all of $V_{\bar 0}$, so $\theta = 0$. Therefore $\theta \mapsto A_\theta(1) \in \mathbb{C}^{|I||J|}$ is injective on $\operatorname{Annih}(C_2(V_{\bar 0})) \cap V_{\bar 0}'$. Because $C_2(V_{\bar 0}) = \bigoplus_{n \ge 0} C_2(V_{\bar 0})_n$ is homogeneous and each $(V_{\bar 0})_n$ is finite-dimensional,
$$
\dim\bigl(V_{\bar 0}/C_2(V_{\bar 0})\bigr) = \dim\bigl(\operatorname{Annih}(C_2(V_{\bar 0})) \cap V_{\bar 0}'\bigr) \le |I||J| < \infty.
$$
This completes the proof of Proposition 4. $\square$

## 3.2 Proof of Proposition 5 (Hermitian odd basis and order-$(d-1)$ fermionic energy bounds)

Fix $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 0}$. By [CGH26, Section 3.1], the adjoint sign $(-1)^{2d^2 + d} = (-1)^{d + 1/2}$ belongs to $\{+1, -1\} \subset \mathbb{R}$. Because $\theta$ is an antilinear involution commuting with $L_0$ and $L_1$, the operator $\alpha_d := (-1)^{2d^2 + d}\theta$ preserves $(V_{\bar 1})_d \cap \ker L_1$ and satisfies
$$
\alpha_d^2 = (-1)^{2d^2 + d}\,\theta \circ (-1)^{2d^2 + d}\theta = \bigl((-1)^{2d^2 + d}\bigr)^2 \theta^2 = +\mathrm{id}.
$$
Hence $(V_{\bar 1})_d \cap \ker L_1$ is the complexification of its real fixed-point space $\{b \in (V_{\bar 1})_d \cap \ker L_1 : \alpha_d(b) = b\}$ (explicitly, if $a_{\mathbb{R}} \in V_{\mathbb{R}} \cap (V_{\bar 1})_d \cap \ker L_1$ satisfies $\theta(a_{\mathbb{R}}) = a_{\mathbb{R}}$, then $b = a_{\mathbb{R}}$ when $(-1)^{2d^2+d} = +1$ and $b = i a_{\mathbb{R}}$ when $(-1)^{2d^2+d} = -1$ satisfies $\alpha_d(b) = b$). For every fixed vector $b$ of $\alpha_d$, [CGH26, Section 3.1] gives
$$
(b_r u \mid w) = (-1)^{2d^2 + d}(u \mid (\theta b)_{-r} w) = (u \mid (\alpha_d b)_{-r} w) = (u \mid b_{-r} w) \qquad \forall r \in \mathbb{Z} - \tfrac{1}{2},\; \forall u, w \in V,
$$
that is, $b_r^* = +b_{-r}$.

Now let $b \in (V_{\bar 1})_d \cap \ker L_1$ satisfy $b_r^* = +b_{-r}$, and let $\xi_h \in V_h$ ($h \in \tfrac{1}{2}\mathbb{Z}_{\ge 0}$). Using $b_r^* = b_{-r}$ and the VOSA Borcherds commutator formula [CGH26, Section 3.1] for the anticommutator $\{b_r, b_{-r}\} = b_r b_{-r} + b_{-r} b_r$ (with $b_r = b_{(r+d-1)}$ and $b_{-r} = b_{(-r+d-1)}$):
$$
\|b_r \xi_h\|^2 + \|b_{-r}\xi_h\|^2 = \bigl(\xi_h \mid \{b_r, b_{-r}\}\xi_h\bigr) = \sum_{j=0}^{2d - 1} \binom{r + d - 1}{j} \bigl(\xi_h \mid (b_{(j)} b)_0 \xi_h\bigr),
$$
where the sum stops at $j = 2d - 1$ because $u^{(j)} := b_{(j)} b \in (V_{\bar 0})_{w_j}$ has integer conformal weight $w_j := 2d - 1 - j \ge 0$ (and $V$ is CFT-type).

- *Weight $d = \tfrac{1}{2}$:* Only $j = 0$ occurs, with $u^{(0)} = b_{(0)}b \in V_0 = \mathbb{C}\Omega$. Since $b_{-1/2} = b_{(-1)}$ and $b_{1/2} = b_{(0)}$,
  $$
  (\Omega \mid b_{(0)}b) = (\Omega \mid b_{1/2} b) = (b_{1/2}^*\Omega \mid b) = (b_{-1/2}\Omega \mid b) = (b \mid b) = \|b\|^2,
  $$
  so $b_{(0)}b = +\|b\|^2 \Omega$ and $\{b_r, b_{-r}\} = \|b\|^2 \mathbf{1}$. Thus $\|b_r \xi_h\|^2 + \|b_{-r}\xi_h\|^2 = \|b\|^2\|\xi_h\|^2$. Summing over orthogonal weight spaces $V_h$ yields $\|b_r \xi\| \le \|b\|\|\xi\|$ for all $\xi \in V$ (order $0$).

- *Weights $d \in \tfrac{1}{2} + \mathbb{Z}_{\ge 1}$:* By unitary $\mathfrak{sl}_2$-decomposition of $(V_{\bar 0})_{w_j}$ ($0 \le w_j \le 2d - 1$), each $u^{(j)}$ decomposes into descendants $u^{(j)} = \sum_{k=0}^{w_j} L_{-1}^k c^{(j, k)}$ of even quasi-primary vectors $c^{(j, k)} \in (V_{\bar 0})_{w'} \cap \ker L_1$ of weight $w' = w_j - k \in \{0, \dots, 2d - 1\}$. Note that for $w' = 1$, every $c \in (V_{\bar 0})_1$ is automatically quasi-primary because $(L_1 c \mid \Omega) = (c \mid L_{-1}\Omega) = 0$ and $V_0 = \mathbb{C}\Omega$. Iterating $(L_{-1} a)_{(n)} = -n a_{(n-1)}$ on the zero mode $a_0 = a_{(\mathrm{wt}(a)-1)}$ gives
  $$
  (L_{-1}^k c^{(j, k)})_0 = (-1)^k w'(w'+1)\cdots(w'+k-1)\,\bigl(c^{(j, k)}\bigr)_0.
  $$
  Splitting each $c^{(j, k)}$ into $\pm 1$-eigenvectors of $(-1)^{w'}\theta$ reduces to Hermitian even quasi-primaries $a \in (V_{\bar 0})_{w'} \cap \ker L_1$.

  By Proposition 4, $A := V_{\bar 0}$ is a simple CFT-type $C_2$-cofinite unitary VOA. Restricting $Y$ to $A = V_{\bar 0}$ acting on $W := V = V_{\bar 0} \oplus V_{\bar 1}$ defines a unitary grading-restricted $A$-module matching the internal Lean 4 structures \nolinkurl{GradingRestrictedModule} (\nolinkurl{ModuleEnergyModel.lean:12-20}) and \nolinkurl{GradingRestrictedModule.UnitaryStructure} (\nolinkurl{ModuleEnergyModel.lean:61-67}) in `openai/math` verbatim (audited field-by-field in Section 4.1): finite-dimensional $L_0$-eigenspaces $W_z = V_z$ ($z \in \frac{1}{2}\mathbb{Z}_{\ge 0}$), weights bounded below by $B = 0$, two energy bands $\tau = 0$ ($V_{\bar 0}$) and $\tau = \tfrac{1}{2}$ ($V_{\bar 1}$) inside `EnergyBand` ($\{t \in \mathbb{R} : 0 \le t < 1\}$, \nolinkurl{ModuleBands.lean:10}), and invariance $(a_{(n)}x \mid y) = (x \mid (-1)^{w'} \sum_{l=0}^{w'} \frac{1}{l!} (L_1^l \theta a)_{(2w'-l-n-2)} y)$ matching [CGH26, Section 3.1] for even $a \in (V_{\bar 0})_{w'}$ (where $(-1)^{2(w')^2 + w'} = (-1)^{w'}$).

  Importing the two internal $C_2$-cofinite bosonic module-energy lemmas from `openai/math` (commit `0a7d702ba`)---\nolinkurl{optimal_quasiPrimary_energyBound} (\nolinkurl{ModuleOptimalEnergy.lean:59}, for $2 \le w' \le 2d - 1$, yielding $\|a_m x\| \le C_a(1 + |m|)^{2w'}\|(1+L_0)^{w'-1} x\|$) and \nolinkurl{current_linear_energyBound} (\nolinkurl{ModuleCurrentEnergy.lean:16}, for $w' = 1$, yielding $\|a_m x\| \le C_a(1+|m|)\|(1+L_0) x\|$), both requiring only `hc : A.toVertexAlgebra.C2Cofinite` (and when $V_{\bar 0}$ is strongly rational, stated directly in [OAI26, Theorem 3.1])---and evaluating at $m = 0$ on every $\xi_h \in V_h$ gives constants $C_a > 0$ such that
  $$
  \bigl|\bigl(\xi_h \mid a_0 \xi_h\bigr)\bigr| \le \|a_0 \xi_h\|\|\xi_h\| \le
  \begin{cases}
  C_a \|\xi_h\|^2 & (w' = 0), \\
  C_a (1 + h)\|\xi_h\|^2 & (w' = 1), \\
  C_a (1 + h)^{w' - 1}\|\xi_h\|^2 & (2 \le w' \le 2d - 1).
  \end{cases}
  $$
  Since $d \ge \tfrac{3}{2}$, we have $2d - 2 \ge 1$ and $w' - 1 \le 2d - 2$ for every $w' \le 2d - 1$, so every term obeys $|(\xi_h \mid (u^{(j)})_0 \xi_h)| \le K_j (1 + h)^{2d - 2}\|\xi_h\|^2$. Because $|\binom{r + d - 1}{j}| \le M_j (1 + |r|)^j \le M_j (1 + |r|)^{2d - 1}$ for $0 \le j \le 2d - 1$, summing over $j$ gives a constant $C_b > 0$ with
  $$
  \|b_r \xi_h\|^2 \le \|b_r \xi_h\|^2 + \|b_{-r}\xi_h\|^2 \le C_b^2 (1 + |r|)^{2d - 1} (1 + h)^{2d - 2}\|\xi_h\|^2.
  $$
  Since $b_r V_h \subseteq V_{h-r}$ maps distinct orthogonal $L_0$-eigenspaces into distinct orthogonal $L_0$-eigenspaces, summing squared norms over $h \in \tfrac{1}{2}\mathbb{Z}_{\ge 0}$ and taking square roots yields
  $$
  \|b_r \xi\| \le C_b (1 + |r|)^{d - 1/2}\|(1 + L_0)^{d-1}\xi\| \qquad \forall r \in \mathbb{Z} - \tfrac{1}{2},\; \forall \xi \in V. \qquad \square
  $$

## 3.3 Proof of Proposition 6 (Strong graded-locality across all minimal odd weights)

Let $d := \min\{n \in \tfrac{1}{2} + \mathbb{Z}_{\ge 0} : V_n \ne 0\}$ and pick a nonzero Hermitian vector $b \in (V_{\bar 1})_d$ (Proposition 5). By minimality of $d$, $L_n b \in (V_{\bar 1})_{d-n} = 0$ for all $n \ge 1$, so $b$ is primary. By Proposition 4 and the internal Lean 4 lemma \nolinkurl{cklwStrongLocal_and_conformalNet} (\nolinkurl{ConformalNetContinuation.lean:76} in `openai/math`, commit `0a7d702ba`; or [OAI26, Corollary 3.4] when $V_{\bar 0}$ is strongly rational), $V_{\bar 0}$ is a simple strongly local unitary VOA; by Proposition 5 (or [CGH26, Theorem 4.8]), $V$ is energy-bounded. We treat the three weight regimes separately.

**Case 1 ($d = \tfrac{1}{2}$).** By Proposition 5, $\|b_r \xi\| \le \|b\|\|\xi\|$ for all $r \in \mathbb{Z} - \tfrac{1}{2}$, so for every $g \in C_\chi^\infty(S^1)$, $Y(b, g)$ is a bounded operator on $\mathcal{H}$ (with $\|Y(b, g)\| \le \|b\|\sum_r |\hat{g}_r| < \infty$). Fix $I \in \mathcal{J}$, $a \in V_{\bar 0} \cup \{b\}$, $f \in C_{p(a)}^\infty(S^1)$ with $\operatorname{supp}(f) \subset I$, and $g \in C_\chi^\infty(S^1)$ with $\operatorname{supp}(g) \subset I'$. By Wightman locality ([CGH26, Proposition A.1], `prop:wightman_locality`) and the invariant core property ([CGH26, Lemma 4.11 and Proposition 4.13]), the bounded operator $Y(b, g)$ commutes with $Z Y(a, f) Z^*$ on the core $\mathcal{H}^\infty$ of $Z Y(a, f) Z^*$, and likewise $Y(b, g)^* = Y(b, \bar{g})$ commutes with $Z Y(a, f) Z^*$ on $\mathcal{H}^\infty$. By closure, $Y(b, g)$ strongly commutes with $Z Y(a, f) Z^*$, so $\mathcal{A}_{\{b\}}(I') \subseteq Z \mathcal{A}_{V_{\bar 0} \cup \{b\}}(I)' Z^*$. Applying [CGH26, Theorem 6.8] (\nolinkurl{theo:V_strongly_graded-local_iff_V_0_and_v_are}) concludes that $V$ is strongly graded-local.

**Case 2 ($d = \tfrac{3}{2}$).** By Proposition 5, $b$ satisfies energy bounds of order $d - 1 = \tfrac{1}{2} \le 1$, hence linear energy bounds, without assuming that $b$ is an $N = 1$ superconformal vector. For any real $g \in C_\chi^\infty(S^1, \mathbb{R})$ with $\operatorname{supp}(g) \subset I'$, $Y(b, g)$ is symmetric on $\mathcal{H}^\infty$, obeys linear energy bounds, and satisfies $\operatorname{ad}_{L_0}^k Y(b, g) = i^k Y(b, g^{(k)})$ (which also obeys linear energy bounds for every $k \ge 1$). Therefore $Y(b, g)$ is essentially self-adjoint on $\mathcal{H}^\infty$, and by Toledano Laredo ([Tol99, Proposition 2.1 and Corollary 2.2], cited as in the proof of [CGH26, Theorem 7.15]), $e^{it Y(b, g)}$ preserves $\mathcal{H}^\infty$ and $t \mapsto Z Y(a, f) Z^* e^{it Y(b, g)}\Psi$ is differentiable in $\mathcal{H}^\infty$ for every $\Psi \in \mathcal{H}^\infty$ and every $a \in V_{\bar 0} \cup \{b\}$, $\operatorname{supp}(f) \subset I$. By Wightman locality, $c(t) := Z Y(a, f) Z^* e^{it Y(b, g)}\Psi$ satisfies $\frac{d}{dt}c(t) = i Y(b, g)c(t)$ with $c(0) = Z Y(a, f) Z^*\Psi$, whose unique solution is $e^{it Y(b, g)} Z Y(a, f) Z^*\Psi$. Passing from real to complex $g = g_{\mathrm{re}} + i g_{\mathrm{im}}$ yields $\mathcal{A}_{\{b\}}(I') \subseteq Z\mathcal{A}_{V_{\bar 0} \cup \{b\}}(I)'Z^*$, and [CGH26, Theorem 6.8] concludes that $V$ is strongly graded-local.

**Case 3 ($d \in \tfrac{5}{2} + \mathbb{Z}_{\ge 0}$, so $s := d - 1 \in \tfrac{3}{2} + \mathbb{Z}_{\ge 0}$).** Here we cannot apply [CGH26, Theorem 6.8] directly to primary generators of $V_{\bar 0}$ alone without knowing $\mathcal{A}_{\mathcal{F}_{\bar 0}}(I) = \mathcal{A}_{V_{\bar 0}}(I)$ on $\mathcal{H}_{\bar 1}$. Instead, we prove strong graded-commutativity for the entire quasi-primary generating family $\mathcal{F} := \mathcal{F}_{\bar 0} \cup \{b\}$ on all of $\mathcal{H} = \mathcal{H}_{\bar 0} \oplus \mathcal{H}_{\bar 1}$ on a single fixed pair of intervals avoiding the $z = -1$ branch cut, and invoke [CGH26, Theorem 6.4] (`theo:gen_by_quasi_primary`). We proceed in six substeps.

*Substep 3.1 (Fixed intervals avoiding $z = -1$ and flat-bump class).* Fix once and for all the two complementary proper open intervals
$$
I := \{e^{ix} : x \in (0, \pi)\}, \qquad I' := \{e^{ix} : x \in (-\pi, 0)\},
$$
both strictly inside $S^1 \setminus \{-1\}$. Any smooth function supported compactly inside $I$ or $I'$ extends canonically to both $C^\infty(S^1)$ and $C_\chi^\infty(S^1)$ with zero sign jump across $x = \pm\pi$. For any open interval $I_0 = (-L, L) \Subset (-\pi, \pi)$ (or $I_0 \in \{I, I'\}$), define $\mathcal{F}_{\mathrm{flat}}(I_0)$ as the family of smooth nonnegative functions $f \in C_c^\infty(I_0, [0, \infty))$ supported on some $[a_f, b_f] \subset I_0$, strictly positive on $(a_f, b_f)$, and of exact exponentially flat form $c_1 e^{-\alpha_1/(x - a_f)}$ on $(a_f, a_f + \delta_1]$ and $c_2 e^{-\alpha_2/(b_f - x)}$ on $[b_f - \delta_2, b_f)$ for constants $c_i, \alpha_i, \delta_i > 0$.

*Substep 3.2 (Half-integer flat-bump global-to-local energy bound).* Fix $L \in (0, \pi)$, $f \in \mathcal{F}_{\mathrm{flat}}((-L, L))$ with $\operatorname{supp}(f) = [a_f, b_f] \subset (-L, L)$, and set
$$
\eta := \frac{\pi - L}{2}, \qquad \epsilon_0 := \frac{\pi - L}{4}, \qquad \delta' := \frac{\eta(\pi - L)}{\pi}.
$$
Fix a real cutoff $g_0 \in C_\chi^\infty(S^1, \mathbb{R})$ such that $g_0(e^{ix}) \equiv 1$ on $[-(L + \eta), L + \eta]$ and $g_0(e^{ix}) \equiv 0$ identically on the neighborhood $|x \mp \pi| \le \epsilon_0$ of $z = -1$ (extended antiperiodically). For each integer $n \ge 1$, put $f_n(x) := f(x) + \tfrac{1}{n}$,
$$
N_n := \frac{1}{2\pi}\int_{-\pi}^{\pi} \frac{du}{f_n(u)}, \qquad \tau_n(x) := -\pi + \frac{1}{N_n}\int_{-\pi}^{x} \frac{du}{f_n(u)} \qquad (x \in [-\pi, \pi]),
$$
and let $\phi_n := \tau_n^{-1} \in \mathrm{Diff}^+(S^1)$ be the inverse diffeomorphism. Since $\tau_n(\pm\pi) = \pm\pi$ is strictly increasing, the straight-line isotopy $\tau_{n, t}(x) = (1 - t)x + t\tau_n(x)$ lifts $\phi_n$ canonically to $\gamma_n \in \mathrm{Diff}^+(S^1)^{(2)}$ with $\phi_{\gamma_n^{-1}}(x) = \tau_n(x) \in (-\pi, \pi]$ for $x \in (-\pi, \pi]$, so the sign factor of [CGH26, Remark 4.22] is identically $\epsilon_{\gamma_n^{-1}}(z) \equiv +1$.

We check the exact bounds on $\tau_n$: because $f \ge 0$ vanishes on $[-\pi, -L] \cup [L, \pi]$ (measure $2(\pi - L)$), we have $2(\pi - L)n \le 2\pi N_n \le 2\pi n$, so the constant slope of $\tau_n$ outside $[-L, L]$ obeys
$$
1 \le \frac{n}{N_n} \le \frac{\pi}{\pi - L}.
$$
On $[-\pi, -L]$, $\tau_n(x) = -\pi + \frac{n}{N_n}(x + \pi) \ge x$, so $\tau_n(-L) \ge -L$; symmetrically, on $[L, \pi]$, $\tau_n(x) = \pi - \frac{n}{N_n}(\pi - x) \le x$, so $\tau_n(L) \le L$. By monotonicity of $\tau_n$, $\tau_n([-L, L]) \subseteq [-L, L]$. For $x \in [L, L + \delta']$, $\tau_n(x) \le L + \frac{n}{N_n}\delta' \le L + \frac{\pi}{\pi - L}\delta' = L + \eta$, and symmetrically $\tau_n(-L - \delta') \ge -(L + \eta)$; hence
$$
\tau_n([-L - \delta', L + \delta']) \subseteq [-(L + \eta), L + \eta] \implies g_0(e^{i\tau_n(x)}) \equiv 1 \text{ on } [-L - \delta', L + \delta'].
$$
Similarly, for $|x \mp \pi| \le \frac{\pi - L}{\pi}\epsilon_0$, the slope bound gives $|\tau_n(x) \mp \pi| \le \epsilon_0$, so $g_0(e^{i\tau_n(x)}) \equiv 0$ identically on a uniform neighborhood of $z = -1$ for all $n \ge 1$.

By [CGH26, Remarks 4.22 and 4.25], since $\phi_n'(\tau_n(x)) = 1/\tau_n'(x) = N_n f_n(x)$ and $\epsilon_{\gamma_n^{-1}} \equiv +1$,
$$
\bigl(\alpha_d(\gamma_n) g_0\bigr)(e^{ix}) = \bigl(N_n f_n(x)\bigr)^{d-1} g_0(e^{i\tau_n(x)}) = N_n^{d-1} g_n(e^{ix}), \qquad g_n(e^{ix}) := f_n(x)^{d-1} g_0(e^{i\tau_n(x)}).
$$

*Substep 3.3 (Two-regime Faà di Bruno convergence $g_n \to f^{d-1}$ in $C_\chi^\infty(S^1)$).* We prove that $g_n \to f^{d-1}$ in $C^k$ for every $k \ge 0$, uniformly on $[-\pi, \pi]$, with uniform vanishing near $z = -1$.

- *Outside $[-L - \delta', L + \delta']$:* Here $f \equiv 0$, $f_n \equiv \tfrac{1}{n}$, and $\tau_n$ is affine with slope $\frac{n}{N_n} \in [1, \frac{\pi}{\pi - L}]$ and zero higher derivatives. Hence for every $k \ge 0$,
  $$
  \begin{aligned}
  \sup_{|x| \ge L + \delta'} \bigl|\partial_x^k g_n(e^{ix})\bigr|
  &= n^{-(d-1)}\left(\frac{n}{N_n}\right)^k \sup_{|x| \ge L + \delta'} |g_0^{(k)}(e^{i\tau_n(x)})| \\
  &\le n^{-(d-1)}\left(\frac{\pi}{\pi - L}\right)^k \|g_0^{(k)}\|_\infty \xrightarrow{n \to \infty} 0.
  \end{aligned}
  $$
- *On $[-L - \delta', L + \delta']$:* Here $g_0(e^{i\tau_n(x)}) \equiv 1$, so $g_n(e^{ix}) - f(x)^s = (f(x) + \varepsilon)^s - f(x)^s$ with $\varepsilon := \tfrac{1}{n}$ and $s = d - 1 \ge \tfrac{3}{2}$. On any compact subset of $(a_f, b_f)$, $f$ is bounded away from $0$, so $(f + \varepsilon)^s \to f^s$ in $C^\infty$ uniformly. Near the left endpoint $a_f^+$ (after shifting $a_f = 0$), $f(x) = c e^{-\alpha/x}$ ($c, \alpha > 0$) has derivatives $f^{(j)}(x) = f(x) P_j(1/x)$ where $P_j$ is a polynomial of degree $2j$. By Faà di Bruno's formula, for any $k \ge 1$ and $x > 0$,
  $$
  \partial_x^k \bigl[(f(x) + \varepsilon)^s - f(x)^s\bigr] = \sum_{m=1}^{k} s(s-1)\cdots(s-m+1)\,\Bigl((f + \varepsilon)^{s-m} - f^{s-m}\Bigr) f^m Q_{k, m}(1/x),
  $$
  where $Q_{k, m}(1/x)$ is a polynomial in $1/x$ of degree at most $2k$. Because $\frac{1}{x} = \frac{1}{\alpha}(\log c - \log f)$, we have $|Q_{k, m}(1/x)| \le C_{k, m}(1 + |\log f|)^{2k}$ on $(0, \delta_1]$. Split each $m$-th summand at $f = \varepsilon$:

  - *Regime $0 < f \le \varepsilon$:* Since $f + \varepsilon \in (\varepsilon, 2\varepsilon]$, $(f + \varepsilon)^{s - m} \le \max((2\varepsilon)^{s-m}, \varepsilon^{s-m}) = C_{s, m} \varepsilon^{s - m}$, and $f^m = f^{1/2} f^{m - 1/2} \le f^{1/2}\varepsilon^{m - 1/2}$ (since $m \ge 1 \implies m - \tfrac{1}{2} \ge \tfrac{1}{2} > 0$). Also $f^s = f^{1/2} f^{s - 1/2} \le f^{1/2} \varepsilon^{s - 1/2}$. Therefore
    $$
    \bigl|(f + \varepsilon)^{s-m} - f^{s-m}\bigr| f^m |Q_{k, m}(1/x)| \le C'_{s, k, m}\,\varepsilon^{s - 1/2} \cdot f^{1/2}(1 + |\log f|)^{2k} = O(\varepsilon^{s - 1/2}) = O(\varepsilon),
    $$
    since $f^{1/2}(1 + |\log f|)^{2k}$ is bounded on $(0, \max f]$ and $s - \tfrac{1}{2} \ge 1$.
  - *Regime $f > \varepsilon$:* By the Mean Value Theorem applied to $t \mapsto t^{s-m}$ on $[f, f + \varepsilon]$, there exists $\xi \in (f, f + \varepsilon) \subset (f, 2f)$ such that $|(f + \varepsilon)^{s-m} - f^{s-m}| = |s - m|\,\varepsilon\,\xi^{s - m - 1} \le C''_{s, m}\,\varepsilon\, f^{s - m - 1}$. Multiplying by $f^m |Q_{k, m}(1/x)|$ gives
    $$
    \bigl|(f + \varepsilon)^{s-m} - f^{s-m}\bigr| f^m |Q_{k, m}(1/x)| \le C'''_{s, k, m}\,\varepsilon \cdot f^{s - 1}(1 + |\log f|)^{2k} = O(\varepsilon),
    $$
    because $s - 1 = d - 2 \ge \tfrac{1}{2} > 0$ makes $f^{s-1}(1 + |\log f|)^{2k}$ bounded on $(0, \max f]$.

  The right endpoint $b_f^-$ is identical. Hence $\sup_x |\partial_x^k[(f+\varepsilon)^s - f^s]| = O(\varepsilon)$ for every $k \ge 0$, proving $g_n \to f^{d-1}$ in $C_\chi^\infty(S^1)$.

*Substep 3.4 (Local energy bound via elementary $r_{f_n} \to r_f$ and half-integer limit).* By Proposition 5, $Y(b, g_0)$ satisfies $\|Y(b, g_0)\Phi\| \le C_{g_0}\|(\mathbf{1} + L_0)^{d-1}\Phi\|$ for all $\Phi \in \mathcal{H}^\infty$. Let $T(h) := Y(\nu, h)$ denote the smeared stress-energy tensor (self-adjoint on core $\mathcal{H}^\infty$ for real $h \in C^\infty(S^1, \mathbb{R})$). For every $\Psi \in \mathcal{H}^\infty$, $U(\gamma_n)^*\Psi \in \mathcal{H}^\infty$ ([CGH26, Section 4.2], discussion preceding Remark 4.19, citing [Tol99, Theorem 5.2.1 and Proposition 5.2.4]). By diffeomorphism covariance of the primary field $Y(b, \cdot)$ ([CGH26, Remark 4.25]) and of $L_0 = T(1)$ ([CTW22, Section 3, proof of Proposition 3.2]),
$$
U(\gamma_n) Y(b, g_0) U(\gamma_n)^* = N_n^{d-1} Y(b, g_n), \qquad U(\gamma_n) L_0 U(\gamma_n)^* = N_n T(f_n) + c(\gamma_n)\mathbf{1}.
$$
By Fewster--Hollands ([FH05, Theorem 4.1], cited as in [CTW22, Section 3]), $T(h)$ is bounded below for every nonnegative $h \in C^\infty(S^1, [0, \infty))$; set $r_h := -\min\mathrm{Sp}(T(h)) \ge 0$. Because $U(\gamma_n)$ is unitary and $\min\mathrm{Sp}(L_0) = 0$, the spectral minimum of $N_n T(f_n) + c(\gamma_n)\mathbf{1}$ is $0$, forcing $c(\gamma_n) = N_n r_{f_n}$ automatically. Therefore
$$
U(\gamma_n)(\mathbf{1} + L_0)U(\gamma_n)^* = N_n A_n, \qquad A_n := T(f_n) + \bigl(r_{f_n} + N_n^{-1}\bigr)\mathbf{1} \ge 0.
$$
Substituting $\Phi = U(\gamma_n)^*\Psi$ into the energy bound for $Y(b, g_0)$ and dividing both sides by $N_n^{d-1} > 0$ gives
$$
\|Y(b, g_n)\Psi\| \le C_{g_0}\|A_n^{d-1}\Psi\| \qquad \forall \Psi \in \mathcal{H}^\infty,\; \forall n \ge 1.
$$
As $n \to \infty$, $N_n \ge \frac{\pi - L}{\pi} n \to \infty$ so $N_n^{-1} \to 0$. Moreover, $T(f_n) = T(f) + \tfrac{1}{n}L_0$ with $L_0 \ge 0$, so for every unit vector $\Psi \in \mathcal{H}^\infty$ (a core for both $T(f)$ and $T(f_n)$),
$$
\min\mathrm{Sp}(T(f)) \le \min\mathrm{Sp}(T(f_n)) \le \langle \Psi, T(f)\Psi\rangle + \frac{1}{n}\langle \Psi, L_0\Psi\rangle.
$$
Choosing unit $\Psi_\varepsilon \in \mathcal{H}^\infty$ with $\langle \Psi_\varepsilon, T(f)\Psi_\varepsilon\rangle \le \min\mathrm{Sp}(T(f)) + \varepsilon$ and letting $n \to \infty$, then $\varepsilon \to 0^+$, yields $\min\mathrm{Sp}(T(f_n)) \to \min\mathrm{Sp}(T(f))$, hence $r_{f_n} \to r_f$. Write $d - 1 = m + \tfrac{1}{2}$ with $m \in \mathbb{Z}_{\ge 1}$. Since $A_n = A + \tfrac{1}{n}L_0 + \delta_n\mathbf{1}$ where $A := T(f) + r_f\mathbf{1} \ge 0$ and $\delta_n := (r_{f_n} - r_f) + N_n^{-1} \to 0$, and $T(f), L_0, \mathbf{1}$ preserve $\mathcal{H}^\infty$, expanding $A_n^k \Psi$ for integer $k \in \{m, m+1\}$ converges in norm to $A^k \Psi$. By the spectral theorem,
$$
\|A_n^{m + 1/2}\Psi\|^2 = \langle A_n^m \Psi, A_n^{m+1}\Psi\rangle \xrightarrow{n \to \infty} \langle A^m \Psi, A^{m+1}\Psi\rangle = \|(T(f) + r_f\mathbf{1})^{d-1}\Psi\|^2.
$$
Meanwhile $Y(b, g_n)\Psi \to Y(b, f^{d-1})\Psi$ by Substep 3.3 and continuity of $g \mapsto Y(b, g)\Psi$ ([CGH26, Lemma 4.11]). We obtain the local energy bound
$$
\|Y(b, f^{d-1})\Psi\| \le C_{g_0}\|(T(f) + r_f\mathbf{1})^{d-1}\Psi\| \qquad \forall \Psi \in \mathcal{H}^\infty,\; \forall f \in \mathcal{F}_{\mathrm{flat}}((-L, L)),
$$
which applies in particular to every $f \in \mathcal{F}_{\mathrm{flat}}(I)$ and every $f \in \mathcal{F}_{\mathrm{flat}}(I')$.

*Substep 3.5 (Integer-power Driessler--Fröhlich for Odd--Odd, Odd--Even, and Even--Even pairs on $\mathcal{H}$).* Let $\mathcal{F}_{\bar 0}$ consist of the conformal vector $\nu$ together with Hermitian bases of $(V_{\bar 0})_{d_2}^{\mathrm{prim}} := \{a \in (V_{\bar 0})_{d_2} : L_n a = 0 \;\forall n \ge 1\}$ across all integer weights $d_2 \ge 1$ (these span $V_{\bar 0}$ as a Virasoro representation and hence generate $V_{\bar 0}$; [CTW22, Remark 3.9], [CGH26, proof of Theorem 6.8]). Set $\mathcal{F} := \mathcal{F}_{\bar 0} \cup \{b\}$; since $V_{\bar 1}$ is an irreducible $V_{\bar 0}$-module ([CGH26, Example 3.4]), $\mathcal{F}$ is a family of Hermitian quasi-primary vectors generating $V$.

Recall the exact hypotheses of the Driessler--Fröhlich criterion ([DF77], stated and proved self-contained as [CTW22, Theorem 3.4], `th:DF`): given a positive self-adjoint operator $H \ge \mathbf{1}$ with core $\mathscr{D}$ and symmetric operators $A, B$ on $\mathscr{D}$, if there exists $C > 0$ such that (DF1) $\|A\Psi\| \le C\|H\Psi\|$ and $\|B\Psi\| \le C\|H\Psi\|$ for all $\Psi \in \mathscr{D}$, (DF2) $\langle H\Psi, A\Phi\rangle - \langle A\Psi, H\Phi\rangle = \langle H\Psi, B\Phi\rangle - \langle B\Psi, H\Phi\rangle = 0$ for all $\Psi, \Phi \in \mathscr{D}$, and (DF3) $\langle A\Psi, B\Phi\rangle = \langle B\Psi, A\Phi\rangle$ for all $\Psi, \Phi \in \mathscr{D}$, then $A$ and $B$ are essentially self-adjoint on any core of $H$ and strongly commute. We verify every hypothesis on $\mathscr{D} := \mathcal{H}^\infty$ for all three parity combinations.

1. *Odd--Odd ($b$ against $b$):* Fix $f_1 \in \mathcal{F}_{\mathrm{flat}}(I')$ and $f_2 \in \mathcal{F}_{\mathrm{flat}}(I)$, and put
   $$
   A := Y(b, f_1^{d-1}), \qquad B := Z Y(b, f_2^{d-1}) Z^* = -i\Gamma Y(b, f_2^{d-1}).
   $$
   Because $b$ is Hermitian ($b_r^* = +b_{-r}$) and $f_j^{d-1} \in C_c^\infty(S^1, \mathbb{R})$ ($j = 1, 2$), $Y(b, f_j^{d-1})$ preserves $\mathcal{H}^\infty$ ([CGH26, Proposition 4.13]) and is symmetric on $\mathcal{H}^\infty$ ([CGH26, proof of Proposition 4.18]: $Y(b, f)^*|_{\mathcal{H}^\infty} = (-1)^{2d^2+d}Y(\theta b, \bar f)|_{\mathcal{H}^\infty} = Y(b, f)|_{\mathcal{H}^\infty}$). Since $Z$ is unitary and commutes with $L_0$, $Z\mathcal{H}^\infty = \mathcal{H}^\infty$, so both $A$ and $B$ are symmetric operators mapping $\mathcal{H}^\infty$ into $\mathcal{H}^\infty$. Put the integer $k := \lceil d - 1\rceil = d - \tfrac{1}{2} \in \mathbb{Z}_{\ge 2}$, choose $q > 0$ large enough that $T_j := T(f_j) + \tfrac{q}{2}\mathbf{1} \ge \mathbf{1}$ and $T_j \ge T(f_j) + r_{f_j}\mathbf{1}$ ($j = 1, 2$; possible by [FH05, Theorem 4.1]), and define the positive self-adjoint operator
   $$
   H := S^k + \mathbf{1} \ge (2^k + 1)\mathbf{1} \ge \mathbf{1}, \qquad S := T(f_1 + f_2) + q\mathbf{1} = T_1 + T_2 \ge 2\mathbf{1}.
   $$
   - *Core $\mathscr{D} = \mathcal{H}^\infty$ for $H$:* Because $S = T(f_1 + f_2) + q\mathbf{1}$ obeys linear energy bounds, $\mathcal{H}^\infty$ is an invariant core of $S$, and the one-parameter unitary group $e^{itS} = e^{itq} e^{itY(\nu, f_1+f_2)}$ preserves $\mathcal{H}^\infty$ with $\frac{d}{dt} e^{itS}\psi = i e^{itS} S\psi$ ([CGH26, Remark 4.19]). For smooth nonnegative mollifiers $\rho_\varepsilon \in C_c^\infty(-\varepsilon, \varepsilon)$ ($\int \rho_\varepsilon = 1$), the bounded operators $R_\varepsilon := \int_{-\varepsilon}^\varepsilon \rho_\varepsilon(t) e^{itS}\,dt$ satisfy $S^k R_\varepsilon = \int_{-\varepsilon}^\varepsilon i^k \rho_\varepsilon^{(k)}(t) e^{itS}\,dt \in B(\mathcal{H})$ by $k$-fold integration by parts. For any $\xi \in \operatorname{Dom}(S^k)$, $R_\varepsilon \xi \to \xi$ and $S^k R_\varepsilon \xi = R_\varepsilon S^k \xi \to S^k \xi$ as $\varepsilon \to 0^+$. Approximating $\xi$ in $\mathcal{H}$ by $\psi_m \in \mathcal{H}^\infty$ gives $R_\varepsilon \psi_m \to R_\varepsilon \xi$ in the graph norm of $S^k$ (by boundedness of $R_\varepsilon$ and $S^k R_\varepsilon$). Finally, for each $\psi \in \mathcal{H}^\infty$, both $t \mapsto e^{itS}\psi$ and $t \mapsto S^k e^{itS}\psi = e^{itS} S^k \psi$ are continuous in $\mathcal{H}$ with values in $\mathcal{H}^\infty$, so Riemann sums in $\mathcal{H}^\infty$ approximate $R_\varepsilon \psi$ in the graph norm of $S^k$ (hence of $H = S^k + \mathbf{1}$). Thus $\mathcal{H}^\infty$ is a core of $H$.
   - *Hypothesis (DF1) (Domination):* Because $f_1$ and $f_2$ have disjoint supports, the smeared Virasoro operators $T(f_1)$ and $T(f_2)$---hence $T_1$ and $T_2$---strongly commute ([CTW22, Lemma 3.6], using only the linear energy bound of $T = Y(\nu, \cdot)$ on $\mathcal{H}$). By joint functional calculus on $\sigma(T_1, T_2) \subseteq [1, \infty)^2$, the inequalities $x^{d-1} \le x^k \le (x + y)^k + 1$ and $y^{d-1} \le y^k \le (x + y)^k + 1$ (since $x, y \ge 1$ and $d - 1 < k$) yield $\|T_j^{d-1}\Psi\| \le \|H\Psi\|$ for $j = 1, 2$, while $0 \le T(f_j) + r_{f_j}\mathbf{1} \le T_j$ (commuting operators) gives $\|(T(f_j) + r_{f_j}\mathbf{1})^{d-1}\Psi\| \le \|T_j^{d-1}\Psi\|$. Combining Substep 3.4 with $[Z, T(f_2)] = 0$ (as $T(f_2)$ is even) and unitarity of $Z$ yields
     $$
     \begin{aligned}
     \|A\Psi\| &\le C_{g_0}\|T_1^{d-1}\Psi\| \le C_{g_0}\|H\Psi\|, \\
     \|B\Psi\| &= \|Y(b, f_2^{d-1})Z^*\Psi\| \le C_{g_0}\|Z^* T_2^{d-1}\Psi\| \le C_{g_0}\|H\Psi\|
     \end{aligned}
     $$
     for all $\Psi \in \mathcal{H}^\infty$.
   - *Hypothesis (DF2) (Weak vanishing commutator with $H$):* Since $H, A, B$ are symmetric on the invariant domain $\mathcal{H}^\infty$, $\langle H\Psi, A\Phi\rangle - \langle A\Psi, H\Phi\rangle = \langle \Psi, [H, A]\Phi\rangle$ for all $\Psi, \Phi \in \mathcal{H}^\infty$. Because $b$ is primary of weight $d$ and $f_1 \in \mathcal{F}_{\mathrm{flat}}(I')$ is exponentially flat (so $f_1^{d-1} \in C_c^\infty(I', \mathbb{R})$ with $\partial_x(f_1^{d-1}) = (d-1)f_1^{d-2}f_1'$ identically on $S^1$, both sides vanishing to infinite order at endpoints since $d - 2 \ge \tfrac{1}{2} > 0$), [CGH26, proof of Proposition 4.24 and Remark 4.25] gives on $\mathcal{H}^\infty$:
     $$
     i[T(f_1), A]\Phi = Y\bigl(b,\; (d-1)f_1' f_1^{d-1} - f_1 \partial_x(f_1^{d-1})\bigr)\Phi = Y(b, 0)\Phi = 0.
     $$
     Moreover $[T(f_2), A]\Phi = 0$ on $\mathcal{H}^\infty$ by disjoint supports ($\operatorname{supp}(f_2) \subset I$, $\operatorname{supp}(f_1^{d-1}) \subset I'$) and Wightman locality ([CGH26, Proposition A.1 and Proposition 4.13]). Hence $[S, A]\Phi = 0$ on $\mathcal{H}^\infty$. Because $S(\mathcal{H}^\infty) \subseteq \mathcal{H}^\infty$ and $A(\mathcal{H}^\infty) \subseteq \mathcal{H}^\infty$, finite induction yields $[S^k, A]\Phi = \sum_{j=0}^{k-1} S^j[S, A]S^{k-1-j}\Phi = 0$, so $[H, A]\Phi = 0$ and $\langle H\Psi, A\Phi\rangle - \langle A\Psi, H\Phi\rangle = 0$. Identically $[S, Y(b, f_2^{d-1})]\Phi = 0$ on $\mathcal{H}^\infty$, and since $[Z, S] = 0$ and $Z\mathcal{H}^\infty = \mathcal{H}^\infty$, $[H, B]\Phi = Z[H, Y(b, f_2^{d-1})]Z^*\Phi = 0$, giving $\langle H\Psi, B\Phi\rangle - \langle B\Psi, H\Phi\rangle = 0$.
   - *Hypothesis (DF3) (Weak commutation $\langle A\Psi, B\Phi\rangle = \langle B\Psi, A\Phi\rangle$):* By disjoint supports and Wightman locality ([CGH26, Proposition A.1 and Proposition 4.13]), $Y(b, f_1^{d-1})$ and $Y(b, f_2^{d-1})$ anticommute on $\mathcal{H}^\infty$, while the parity operator $\Gamma$ anticommutes with the odd operator $A = Y(b, f_1^{d-1})$. Therefore, for every $\Phi \in \mathcal{H}^\infty$,
     $$
     A B\Phi = A(-i\Gamma)Y(b, f_2^{d-1})\Phi = +i\Gamma A Y(b, f_2^{d-1})\Phi = -i\Gamma Y(b, f_2^{d-1})A\Phi = B A\Phi.
     $$
     Since $A, B$ are symmetric on $\mathcal{H}^\infty$, $\langle A\Psi, B\Phi\rangle - \langle B\Psi, A\Phi\rangle = \langle \Psi, [A, B]\Phi\rangle = 0$ for all $\Psi, \Phi \in \mathcal{H}^\infty$.

   By [CTW22, Theorem 3.4], $\overline{A}$ and $\overline{B}$ are self-adjoint and strongly commute.
2. *Odd--Even ($b$ against $a \in \mathcal{F}_{\bar 0}$):*
   - If $a \in (V_{\bar 0})_1 \cup \{\nu\}$ and $f_2 \in C_c^\infty(I, \mathbb{R})$ (or symmetrically $f_1 \in C_c^\infty(I', \mathbb{R})$), $Y(a, f_2)$ obeys linear energy bounds on $\mathcal{H} = \mathcal{H}_{\bar 0} \oplus \mathcal{H}_{\bar 1}$ (internal Lean 4 lemma \nolinkurl{ModuleCurrentEnergy.lean:16} for $d_2 = 1$, or [OAI26, Theorem 3.1] when $V_{\bar 0}$ is strongly rational; Virasoro linear bound for $\nu$) and weakly commutes with $Y(b, g)$ for every $g$ supported in $I'$. As in Case 2 (via Toledano Laredo [Tol99, Proposition 2.1 and Corollary 2.2]), $Y(a, f_2) = Z Y(a, f_2) Z^*$ strongly commutes with $Y(b, g)$.
   - If $a \in \mathcal{F}_{\bar 0}$ is an even Hermitian primary of integer weight $d_2 \ge 2$, evaluating the internal Lean 4 lemma \nolinkurl{ModuleOptimalEnergy.lean:59} (or [OAI26, Theorem 3.1] when $V_{\bar 0}$ is strongly rational) at $m = 0$ on the unitary $V_{\bar 0}$-module $M = V = V_{\bar 0} \oplus V_{\bar 1}$ yields the global zero-mode bound $\|a_0\Psi\| \le C_a\|(1 + L_0)^{d_2 - 1}\Psi\|$ on $V$. Applying [CTW22, Proposition 3.2] (which requires only a positive-energy unitary Virasoro representation on $\mathcal{H}$ and this optimal global zero-mode bound) gives $\|Y(a, f_2^{d_2-1})\Psi\| \le C_a\|(T(f_2) + r_{f_2}\mathbf{1})^{d_2-1}\Psi\|$ on $\mathcal{H}^\infty$ for every $f_2 \in \mathcal{F}_{\mathrm{flat}}(I)$. Putting $A := Y(b, f_1^{d-1})$, $B := Z Y(a, f_2^{d_2-1}) Z^* = Y(a, f_2^{d_2-1})$ (since $a$ is even, $[Z, Y(a, f_2^{d_2-1})] = 0$), and $H := S^k + \mathbf{1}$ with $k := \max(d - \tfrac{1}{2}, d_2 - 1) \in \mathbb{Z}_{\ge 2}$, the exact verification of Core, (DF1), (DF2), and (DF3) above applies verbatim (with $[A, B]\Phi = 0$ directly by Wightman locality since $p(a) = 0$). By [CTW22, Theorem 3.4], $\overline{A}$ and $\overline{B}$ are self-adjoint and strongly commute (and symmetrically with $I'$ and $I$ swapped).
3. *Even--Even ($a_1, a_2 \in \mathcal{F}_{\bar 0}$ on all of $\mathcal{H} = \mathcal{H}_{\bar 0} \oplus \mathcal{H}_{\bar 1}$):* Because the internal Lean 4 lemmas \nolinkurl{ModuleOptimalEnergy.lean:59} and \nolinkurl{ModuleCurrentEnergy.lean:16} (or [OAI26, Theorem 3.1] when $V_{\bar 0}$ is strongly rational) hold on the full module $M = V = V_{\bar 0} \oplus V_{\bar 1}$, applying [CTW22, Proposition 3.2, Theorem 3.5, and Lemma 3.6] on the Hilbert space $\mathcal{H}$ shows that for every $a_1, a_2 \in \mathcal{F}_{\bar 0}$, $Y(a_1, f_1^{d_1-1})$ (or $Y(a_1, f_1)$ if $a_1 \in (V_{\bar 0})_1 \cup \{\nu\}$) and $Y(a_2, f_2^{d_2-1})$ (or $Y(a_2, f_2)$) strongly commute on all of $\mathcal{H} = \mathcal{H}_{\bar 0} \oplus \mathcal{H}_{\bar 1}$ whenever $f_1 \in \mathcal{F}_{\mathrm{flat}}(I')$ and $f_2 \in \mathcal{F}_{\mathrm{flat}}(I)$.

*Substep 3.6 (Difference spanning, closedness-based rotation mollification, and [CGH26, Theorem 6.4]).* First, for any open interval $J \in \{\tilde I', \tilde I\}$ compactly contained in $I'$ or $I$, any $s \in \tfrac{1}{2}\mathbb{Z}_{\ge 2}$, and any real $g \in C_c^\infty(J, \mathbb{R})$ with $\operatorname{supp}(g) \subseteq [a_0, b_0] \subset (a, b) \Subset J$, choose a smooth bump $\psi \in \mathcal{F}_{\mathrm{flat}}(J)$ supported on $[a, b]$, strictly positive on $(a, b)$, identically $1$ on $[a_0, b_0]$, and equal to $e^{-1/(x-a)}$ near $a^+$ and $e^{-1/(b-x)}$ near $b^-$ (glued smoothly inside $(a, a_0)$ and $(b_0, b)$). Taking $M > \|g\|_\infty + 1$, both $f_1 := (M\psi)^{1/s}$ and $f_2 := (M\psi + g)^{1/s}$ are strictly positive on $(a, b)$, agree identically with $M^{1/s} e^{-1/(s(x-a))}$ near $a^+$ and $M^{1/s} e^{-1/(s(b-x))}$ near $b^-$, hence belong to $\mathcal{F}_{\mathrm{flat}}(J)$, and satisfy
$$
g = f_2^s - f_1^s.
$$

For any $\tilde I \Subset I$, let $\mathcal{M}_+(\tilde I) \subseteq B(\mathcal{H})$ be the von Neumann algebra generated by all $Z Y(a_2, f_2^{d_2-1}) Z^*$ ($a_2 \in \mathcal{F} \setminus ((V_{\bar 0})_1 \cup \{\nu\})$, $f_2 \in \mathcal{F}_{\mathrm{flat}}(\tilde I)$) and $Y(a_2, f_2)$ ($a_2 \in (V_{\bar 0})_1 \cup \{\nu\}$, $f_2 \in C_c^\infty(\tilde I, \mathbb{R})$). Fix any $a_1 \in \mathcal{F}$, any complex $g_1 = g_{\mathrm{re}} + i g_{\mathrm{im}} \in C_{p(a_1)}^\infty(S^1, \mathbb{C})$ with $\operatorname{supp}(g_1) \subset \tilde I' \Subset I'$, and any $x \in \mathcal{M}_+(\tilde I)$. Choose $\delta > 0$ so that $e^{it}\tilde I' \Subset I'$ and $e^{it}\tilde I \Subset I$ for all $|t| < \delta$ (never touching $z = \pm 1$). For $|t| < \delta$, rotation covariance of quasi-primary fields ([CGH26, Proposition 4.24]) maps $\mathcal{F}_{\mathrm{flat}}(\tilde I')$ into $\mathcal{F}_{\mathrm{flat}}(I')$ with sign $+1$, so $e^{itL_0} x e^{-itL_0}$ commutes strongly with every generator $Y(a_1, f_1^{d_1-1})$ ($f_1 \in \mathcal{F}_{\mathrm{flat}}(\tilde I')$, or $Y(a_1, f_1)$ if $a_1 \in (V_{\bar 0})_1 \cup \{\nu\}$). Pick smooth approximate identities $\varphi_n \in C_c^\infty(-\delta, \delta)$ ($\varphi_n \ge 0$, $\int \varphi_n = 1$, $\operatorname{supp}(\varphi_n) \subset (-1/n, 1/n)$) and set
$$
x_n := \int_{-\delta}^{\delta} \varphi_n(t)\, e^{itL_0} x e^{-itL_0}\, dt \in B(\mathcal{H}).
$$
Integration by parts shows $x_n \mathcal{H}^\infty \subseteq \mathcal{H}^\infty$, $x_n \to x$ strongly on $\mathcal{H}$, and closedness of each generator implies $x_n Y(a_1, f_1^{d_1-1})\Psi = Y(a_1, f_1^{d_1-1}) x_n\Psi$ on $\mathcal{H}^\infty$. Decomposing $g_{\mathrm{re}} = f_{1,+}^{d_1-1} - f_{1,-}^{d_1-1}$ and $g_{\mathrm{im}} = \tilde f_{1,+}^{d_1-1} - \tilde f_{1,-}^{d_1-1}$ in $\mathcal{F}_{\mathrm{flat}}(\tilde I')$ and using linearity of $Y(a_1, \cdot)$ on $\mathcal{H}^\infty$ yields
$$
x_n Y(a_1, g_1)\Psi = Y(a_1, g_1) x_n \Psi \qquad \forall \Psi \in \mathcal{H}^\infty.
$$
Letting $n \to \infty$ and using closedness of $Y(a_1, g_1)$ on its core $\mathcal{H}^\infty$ ([CGH26, Lemma 4.11]) gives $x Y(a_1, g_1) \subseteq Y(a_1, g_1) x$ (and identically for $x^*$). Hence $\mathcal{M}_+(\tilde I) \subseteq \mathcal{A}_{\mathcal{F}}(I')'$ for every $\tilde I \Subset I$, so every $y \in \mathcal{A}_{\mathcal{F}}(I')$ commutes strongly with every generator of $\mathcal{M}_+(\tilde I)$.

Repeating the rotation-mollification argument in the second slot: for any $\tilde I' \Subset I'$, any $y \in \mathcal{A}_{\mathcal{F}}(\tilde I')$, any $a_2 \in \mathcal{F}$, and any complex $g_2 \in C_{p(a_2)}^\infty(S^1, \mathbb{C})$ with $\operatorname{supp}(g_2) \subset \tilde I \Subset I$, the mollified operators $y_n = \int_{-\delta}^\delta \varphi_n(t) e^{itL_0} y e^{-itL_0}\,dt$ belong to $\mathcal{A}_{\mathcal{F}}(I')$ (by [CGH26, Proposition 4.24]), preserve $\mathcal{H}^\infty = Z\mathcal{H}^\infty$, converge strongly to $y$, and commute with $Z Y(a_2, g_2) Z^*$ on $\mathcal{H}^\infty$ via difference spanning inside $\tilde I$. By closedness of $Z Y(a_2, g_2) Z^*$ on its core $\mathcal{H}^\infty$, $y$ commutes strongly with $Z Y(a_2, g_2) Z^*$ (and likewise $y^*$). Thus $\mathcal{A}_{\mathcal{F}}(\tilde I') \subseteq (Z\mathcal{A}_{\mathcal{F}}(I)Z^*)' = Z\mathcal{A}_{\mathcal{F}}(I)'Z^*$ for every $\tilde I' \Subset I'$. Taking the supremum over $\tilde I' \Subset I'$ gives
$$
\mathcal{A}_{\mathcal{F}}(I') \subseteq Z\mathcal{A}_{\mathcal{F}}(I)'Z^*
$$
(note also that $Z^*\mathcal{A}_{\mathcal{F}}(I')'Z = Z\Gamma\mathcal{A}_{\mathcal{F}}(I')'\Gamma Z^* = Z\mathcal{A}_{\mathcal{F}}(I')'Z^*$ since $Z^* = \Gamma Z$ and $\Gamma$ normalizes $\mathcal{A}_{\mathcal{F}}(I')$). All hypotheses of [CGH26, Theorem 6.4] (`theo:gen_by_quasi_primary`) are now satisfied: $V$ is a simple energy-bounded unitary VOSA (by Proposition 5 and [CGH26, Theorem 4.8]); $\mathcal{F} = \mathcal{F}_{\bar 0} \cup \{b\}$ consists strictly of quasi-primary vectors (with no energy-order restriction required by Theorem 6.4); $\mathcal{F}$ generates $V$ as a VOSA (via [CTW22, Remark 3.9] and [CGH26, Example 3.4]); and $\mathcal{A}_{\mathcal{F}}(I') \subseteq Z\mathcal{A}_{\mathcal{F}}(I)'Z^*$ holds for the single proper open interval $I = \{e^{ix} : x \in (0, \pi)\} \in \mathcal{J}$. Therefore [CGH26, Theorem 6.4] implies that $V$ is strongly graded-local and $\mathcal{A}_{\mathcal{F}}(J) = \mathcal{A}_V(J)$ for all $J \in \mathcal{J}$. This completes the proof of Proposition 6. $\square$

## 3.4 Proofs of Theorem 1, Corollary 3, and Corollary 2

**Proof of Theorem 1.** If $V_{\bar 1} = 0$, $V = V_{\bar 0}$ is a simple CFT-type $C_2$-cofinite unitary bosonic VOA, and clause (3) is the internal Lean 4 lemma \nolinkurl{cklwStrongLocal_and_conformalNet} (\nolinkurl{ConformalNetContinuation.lean:76} in `openai/math`, commit `0a7d702ba`, audited in Section 4.1). If $V_{\bar 1} \ne 0$, clause (1) is Proposition 4 (together with unitarity of $V_{\bar 0}$ and $V_{\bar 1}$ inherited from $V$ via [CGH26, Example 3.4]), clause (2) is Proposition 5, and strong graded-locality in clause (3) is Proposition 6. Existence and uniqueness (up to isomorphism) of the irreducible graded-local conformal net $\mathcal{A}_V$ on $S^1$ then follow from [CGH26, Theorems 4.28 and 4.29]. $\square$

**Proof of Corollary 3.** Let $V = V_{\bar 0} \oplus V_{\bar 1}$ be a simple CFT-type unitary VOSA with $V_{\bar 0}$ strongly rational (hence in particular $C_2$-cofinite). If $V_{\bar 1} = 0$, complete rationality of $\mathcal{A}_V = \mathcal{A}_{V_{\bar 0}}$ is [OAI26, Theorem 1.1(4)]. Assume $V_{\bar 1} \ne 0$. By [CGH26, Example 3.4], $V_{\bar 1}$ is an irreducible $V_{\bar 0}$-module, so $V_{\bar 1} = V_{\bar 0} \cdot w$ for any nonzero homogeneous $w \in V_{\bar 1}$. Applying [Miy04, Lemma 2.4] directly to the bosonic $C_2$-cofinite VOA $V_{\bar 0}$ (with finite complement basis $A \subset (V_{\bar 0})_{\ge 1}$ and truncation threshold $N_w \in \mathbb{N}$) shows that $V_{\bar 1}$ is spanned by strictly ordered words $v^1_{(i_1)}\cdots v^k_{(i_k)}w$ with $v^j \in A$ and $i_1 < \cdots < i_k \le N_w$. Every word with $i_1 \le -2$ lies in $(V_{\bar 0})_{(-2)}V_{\bar 1} = C_2(V_{\bar 1})$ (since $v_{(-2-m)} = \frac{1}{(m+1)!}(L_{-1}^m v)_{(-2)}$ for $m \ge 0$), and there are only finitely many words with $-1 \le i_1 < \cdots < i_k \le N_w$. Thus $V_{\bar 1}$ is $C_2$-cofinite as a $V_{\bar 0}$-module, and since $C_2(V_{\bar 0}) \oplus C_2(V_{\bar 1}) \subseteq C_2(V)$, $V$ is $C_2$-cofinite.

Because $V_{\bar 0}$ is strongly rational, the bosonic inputs to Propositions 5--6 come directly from [OAI26, Theorems 1.1 and 3.1, Corollary 3.4] without requiring the $C_2$-only weakening of the internal Lean 4 lemmas; hence $V$ is strongly graded-local and generates $\mathcal{A}_V$ by Theorem 1. By [CGH26, Proposition 6.2] (`prop:fixed_point_correspondence`) applied to the parity group $G = \{1, \Gamma\}$, the Bose subnet $(\mathcal{A}_V)_{\bar 0}$ equals $\mathcal{A}_{V_{\bar 0}}$. By [OAI26, Theorem 1.1(4)], $\mathcal{A}_{V_{\bar 0}}$ is completely rational. By Longo ([Lon03, Proposition 36], cited via [Gau25, Section 2.2] and [CG25, Remark 4.4]), an irreducible graded-local conformal net $\mathcal{A}_V$ is completely rational if and only if its Bose subnet $(\mathcal{A}_V)_{\bar 0}$ is completely rational. Hence $\mathcal{A}_V$ is completely rational. $\square$

**Proof of Corollary 2.** Every nice holomorphic VOSA $V$ with $c \le 24$ and $V_{\bar 1} \ne 0$ is simple, CFT-type, and $C_2$-cofinite ([HM24, Section 2.3 and Definition 2.8]). For $c = 24$, all 969 classified VOSAs (968 cases with nontrivial weight-$1$ or twisted weight-$1$ space plus $VB^\natural \hat\otimes F$ in [HM24, Theorem 8.3 and Remark 8.4], totaled as 969 in [Gau25, Section 1], excluding hypothetical fake copies of $VB^\natural \hat\otimes F$ whose unitarity remains open) are unitary by [Gau25, Proposition 3.5 and Theorem 3.6]; for $c < 24$ (excluding hypothetical fake copies of $VB^\natural$), unitarity is [Gau25, Corollary 3.7] and strong graded-locality plus holomorphicity of $\mathcal{A}_V$ are already proved in [Gau25, Corollary 3.11]. Applying Theorem 1 yields strong graded-locality and the irreducible graded-local conformal net $\mathcal{A}_V$ for every unitary nice holomorphic VOSA with $c \le 24$ and $V_{\bar 1} \ne 0$, in particular for all 59 glueing-type-III nice holomorphic $c = 24$ VOSAs with $V_{1/2} = 0$ left open in [Gau25, Section 1, Theorem 3.10, and Remark 3.13].

To verify that $\mathcal{A}_V$ is holomorphic, we separate $c = 24$ and $c < 24$:

1. *Central charge $c = 24$:* Since $c = 24 \in 8\mathbb{Z}_{>0}$, Höhn and Möller's 2-neighbourhood graph construction ([HM24, Propositions 3.5 and 3.7]; [Gau25, Proposition 3.2]) realizes $V_{\bar 0}$ as an order-$2$ fixed-point subalgebra of a strongly rational holomorphic $c = 24$ bosonic VOA (where [CM16] applies directly), so $V_{\bar 0}$ is strongly rational and $\operatorname{Rep}(V_{\bar 0})$ is a pointed modular tensor category with fusion algebra $\mathbb{C}[\mathbb{Z}_2 \times \mathbb{Z}_2]$ whose four irreducible objects are the vacuum $V_{\bar 0}$, two order-$2$ even simple currents of positive integer conformal weight (twist $+1$), and $V_{\bar 1}$ of half-integer conformal weight (twist $-1$). By Corollary 3, $\mathcal{A}_V$ is completely rational with Bose subnet $\mathcal{A}_{V_{\bar 0}}$. By [OAI26, Theorem 1.1(5)], $\operatorname{Rep}^u(V_{\bar 0}) \simeq \operatorname{Rep}^f(\mathcal{A}_{V_{\bar 0}})$ as unitary modular tensor categories, so $\mathcal{A}_{V_{\bar 0}}$ has those same four irreducible representations, among which $\sigma$ (corresponding to $V_{\bar 1}$) is the unique simple current of twist $-1$. By the simple-current parity argument of [Gau25, proof of Proposition 3.8] (citing [CKL08, Proposition 22 and Corollary 25]), any irreducible Neveu--Schwarz representation $\pi$ of $\mathcal{A}_V$ restricts to $\pi_+ \oplus \pi_-$ ($\pi_- = \pi_+ \sigma$) on $\mathcal{A}_{V_{\bar 0}}$ with opposite statistics phases $\omega_{\pi_-} = -\omega_{\pi_+}$, forcing one of $\pi_+, \pi_-$ to equal $\sigma$ and the other to be the vacuum representation of $\mathcal{A}_{V_{\bar 0}}$; hence $\pi$ is the vacuum representation of $\mathcal{A}_V$. Thus $\mathcal{A}_V$ is holomorphic.
2. *Central charge $c < 24$:* Aside from hypothetical fake copies of $VB^\natural$, holomorphicity of $\mathcal{A}_V$ is already established in [Gau25, Corollary 3.11]. For any unitary nice holomorphic VOSA $V$ with $c < 24$ (including any hypothetical unitary fake copy), Free-Fermion Splitting ([Gau25, Proposition 3.1]) gives $l := 2(24 - c) \in \mathbb{Z}_{>0}$ such that $U := V \hat\otimes F^l$ is a unitary nice holomorphic VOSA with central charge $24$. By case (1) and [CGH26, Corollary 6.6], $\mathcal{A}_U \cong \mathcal{A}_V \hat\otimes \mathcal{F}^l$ is holomorphic; as in [Gau25, proof of Corollary 3.11] (citing [CKL08, Section 2.6]), any non-trivial irreducible representation of $\mathcal{A}_V$ would induce a non-trivial irreducible representation of $\mathcal{A}_V \hat\otimes \mathcal{F}^l \cong \mathcal{A}_U$, a contradiction. Thus $\mathcal{A}_V$ is holomorphic.

*(Alternative categorical route for the 59 $c = 24$ cases:* Because $V_{\bar 0}$ is strongly rational in all 969 $c = 24$ cases of Corollary 2, combining [OAI26, Theorem 1.1 and Theorem 8.1 (`thm:cwx-embedding`)]---which establish strong locality, complete unitarity, and Gui's strong intertwining and strong braiding hypotheses for $V_{\bar 0}$---with Gaudio's simple-current criterion [Gau25, Lemma 2.39] yields an independent categorical proof of strong graded-locality for those 59 cases without using the $C_2$-only extension of Theorem 1.) $\square$

# 4. Verification

## 4.1 Faithfulness and kernel audit of the cited Lean 4 lemmas

As stated in Section 1, OpenAI's preprint [OAI26] and its comparator challenge \nolinkurl{ComparatorChallenges/VertexAlgebraNet.lean} (`theorem main`) assume a strongly rational bosonic VOA (`IsStronglyRational`). Our non-rational $C_2$-cofinite results (Theorem 1 and Propositions 5--6) depend on three **internal Lean 4 lemmas** inside `openai/math` at commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1} (`OAI/RepresentationTheory/VertexAlgebra/`):

1. \nolinkurl{cklwStrongLocal_and_conformalNet} (\nolinkurl{ConformalNetContinuation.lean:76});
2. \nolinkurl{optimal_quasiPrimary_energyBound} (\nolinkurl{ModuleOptimalEnergy.lean:59});
3. \nolinkurl{current_linear_energyBound} (\nolinkurl{ModuleCurrentEnergy.lean:16}).

Because \nolinkurl{ComparatorChallenges/VertexAlgebraNet.lean} certifies only `main` (via \nolinkurl{MainClauseOne.lean:13}, which forwards `hSR.2.2 : A.toVertexAlgebra.C2Cofinite`), and because the module structures \nolinkurl{GradingRestrictedModule} and \nolinkurl{GradingRestrictedModule.UnitaryStructure} sit outside \nolinkurl{VertexAlgebraNet.lean}, we audited every definition in those signatures line-by-line against \nolinkurl{VertexAlgebraNet.lean}, \nolinkurl{MinimalComparator.lean}, and the standard literature ([CKLW18], [CTW22], [CGH26]):

| Lean 4 structure / predicate | Source file | Comparator status | Literature correspondence |
| :--- | :--- | :--- | :--- |
| \nolinkurl{VertexAlgebra}, \nolinkurl{C2Cofinite} | \nolinkurl{VacuumMemNegative.lean:41-49} | Identical in \nolinkurl{VertexAlgebraNet.lean:27-49} | Vacuum, creation, Jacobi, finite $V/C_2(V)$ |
| \nolinkurl{CFTTypeVOA} | \nolinkurl{VacuumMemNegative.lean:116-137} | Identical in \nolinkurl{VertexAlgebraNet.lean:97-118} | $\mathbb{N}$-grading, $V_0 = \mathbb{C}\Omega$, Virasoro, $L_{-1}$ |
| \nolinkurl{CFTTypeVOA.UnitaryStructure} | \nolinkurl{BlockGrowth.lean:416-430} | Identical in \nolinkurl{VertexAlgebraNet.lean:161-175} | Involution \nolinkurl{pct}, $\|\Omega\| = 1$, invariant form |
| \nolinkurl{CKLWStrongLocal}, \nolinkurl{IrreducibleConformalNetStructure} | \nolinkurl{GraphCommutants.lean:173}, \nolinkurl{NetAxioms.lean:47} | Equivalent in \nolinkurl{MinimalComparator.lean:573-674} | \nolinkurl{CKLWStrongLocal_eq}, \nolinkurl{intervalAlgebra_eq}, \nolinkurl{netStructure_of_original} |
| \nolinkurl{WeakModule} | \nolinkurl{VacuumMemNegative.lean:75-79} | Identical in \nolinkurl{VertexAlgebraNet.lean:72-76} | \nolinkurl{StateField}, \nolinkurl{vacuum_mode}, \nolinkurl{ModuleJacobiIdentity} |
| \nolinkurl{GradingRestrictedModule} | \nolinkurl{ModuleEnergyModel.lean:12-20} | **Outside** \nolinkurl{VertexAlgebraNet.lean} | $\mathbb{C}$-grading, $\dim W_z < \infty$, $L_0 = z$, lower bound |
| \nolinkurl{GradingRestrictedModule.UnitaryStructure} | \nolinkurl{ModuleEnergyModel.lean:61-67} | **Outside** \nolinkurl{VertexAlgebraNet.lean} | Invariant module form (formula below) |

Three specific conventions in the uncertified module definitions were checked explicitly:

- *Sesquilinearity and adjoint shift:* Mathlib's complex inner product `inner` (over $\mathbb{C}$) is conjugate-linear in the first slot `x` and linear in the second slot `y`, matching $(\cdot \mid \cdot)$ in [CGH26]. In \nolinkurl{ModuleEnergyModel.lean:61-67}, the field `invariant` asserts
  $$
  \langle a_{(n)}x, y\rangle = \Bigl\langle x,\; (-1)^d \sum_{j=0}^d \frac{1}{j!}\bigl(L_1^j \theta a\bigr)_{(2d-j-n-2)} y\Bigr\rangle \qquad (a \in A_d,\; n \in \mathbb{Z},\; x, y \in W).
  $$
  Scaling $a \mapsto \lambda a$ scales both sides by $\bar{\lambda}$ (since `U.pct` is semilinear over complex conjugation `starRingEnd` and $(-1)^d/j! \in \mathbb{R}$), and the mode index $2d - j - n - 2$ matches $Y(e^{zL_1}(-z^{-2})^{L_0}\theta a, z^{-1})$ verbatim. For even $a \in (V_{\bar 0})_d$ ($d \in \mathbb{Z}_{\ge 0}$), $(-1)^{2d^2+d} = (-1)^d$, so restricting a unitary VOSA $(V, (\cdot \mid \cdot), \theta)$ to $A = V_{\bar 0}$ acting on $W = V = V_{\bar 0} \oplus V_{\bar 1}$ satisfies every field of \nolinkurl{GradingRestrictedModule} (with $B = 0$, $z \in \frac{1}{2}\mathbb{Z}_{\ge 0}$) and \nolinkurl{GradingRestrictedModule.UnitaryStructure}.
- *Mode indexing and energy operator:* In \nolinkurl{ModuleEnergyModel.lean:37-39}, `physicalMode a d m := mode M.fields a (m + d - 1)` matches $a_m$ (so `physicalMode a w' 0` is the zero mode $a_0$), `energyShift := 1 + M.virasoroMode 0` acts as $(1 + h)$ on $V_h$, and `EnergyBand` ($\{t \in \mathbb{R} : 0 \le t < 1\}$, \nolinkurl{ModuleBands.lean:10}) contains both $\tau = 0$ ($V_{\bar 0}$) and $\tau = \tfrac{1}{2}$ ($V_{\bar 1}$). Thus at $m = 0$, `optimal_quasiPrimary_energyBound` ($w' \ge 2$) gives $\|a_0 \xi_h\| \le C_a (1 + h)^{w'-1}\|\xi_h\|$ and `current_linear_energyBound` ($w' = 1$) gives $\|a_0 \xi_h\| \le C_a (1 + h)\|\xi_h\|$.
- *Independent kernel and axiom audit (archived in `lean_audit/`):* Static inspection of all 143 `.lean` files under `OAI/RepresentationTheory/VertexAlgebra/` confirmed 0 `sorry`, 0 `admit`, 0 custom `axiom`, and 0 `native_decide`. On 2026-12-13, we independently built and checked the four declarations (`source_main_clause_one`, `cklwStrongLocal_and_conformalNet`, `optimal_quasiPrimary_energyBound`, and `current_linear_energyBound`) under Lean `v4.34.1` via `lean_audit/check_vosa.lean`: `#print axioms` (`lean_audit/axioms.log`) confirms all four depend strictly on the standard axioms `[propext, Classical.choice, Quot.sound]`, and `lake env leanchecker` (`lean_audit/leanchecker_vosa.log`) passed with exit code `0` in `111.40 s` on Apple M5 Max (18 CPU cores, arm64). Both the faithfulness check and the `leanchecker` run are archived in `lean_audit/`; our own VOSA theorems (Theorem 1, Corollaries 2--3, Propositions 4--6) are proved analytically on paper and are not formalized in Lean 4.

## 4.2 Auxiliary Python verification scripts (`verify/verify.py`, `verify/stress.py`)

The companion archive contains two standalone Python verification scripts (`verify/verify.py` and `verify/stress.py`) using Python 3.9+, `numpy`, `scipy`, and `sympy`. Every summary verdict is printed only after explicit assertions pass, and both scripts begin with `if not __debug__: raise RuntimeError(...)`, refusing execution under `python3 -O`.

**How to verify (from an unpacked archive directory):**

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
python3 -O verify.py   # must exit nonzero with RuntimeError
python3 -O stress.py   # must exit nonzero with RuntimeError
```

**Expected key output lines:**

```text
CORE_VOSA_CHECKS_OK: 6 weights, 8-dim CAR + Klein twist, N=1 & exponent consistency, Faa di Bruno k=0..6 (s=3/2,5/2), 10 asymmetric tau_n configs, 24 Miyamoto matrices det in {+1,-1}
STRESS_VOSA_CHECKS_OK: 6 independent recomputations (incl. F^3 & F^5 Fock norms), 3 boundary checks, 10 mutations rejected (incl. -O refusal), 0 failures
```

**Recorded fresh-unzip runtimes** on Apple M5 Max (18 CPU cores, arm64) (archived in `logs/`): `verify.py` under 4 s, `stress.py` under 2 s; `python3 -O` exits with code 1 and `RuntimeError` on both scripts (`logs/optimized_refused.log`).

| Component | Script | Arithmetic / Nature | Scope checked |
| :--- | :--- | :--- | :--- |
| Adjoint sign & $\alpha_d^2 = +\mathrm{id}$ | `verify.py`, `stress.py` | Exact (`Fraction`) | 6 weights (`verify.py`); 11 weights (`stress.py`) |
| CAR norm & Klein twist $Z A_2 Z^* = -i\Gamma A_2$ | `verify.py`, `stress.py` | Float64 (2 reps) | 8-dim bitmask & 16-dim Jordan--Wigner |
| $N = 1$ Borcherds & energy exponents | `verify.py` (2B--2C) | Exact algebraic consistency | $c \in \{\tfrac{7}{10}, \tfrac{3}{2}, 12\}$; 6 weights $d = \tfrac{1}{2}..\tfrac{11}{2}$ |
| Actual-VOSA Fock-space operator norms (Prop. 5) | `stress.py` (Indep F) | Sparse exact matrices + eigvalsh | $F^{\otimes 3}$ ($d = \tfrac{3}{2}$, $h \le 7$, exact $2h-1$); $F^{\otimes 5}$ ($d = \tfrac{5}{2}$, $h \le 5$, max ratios $0.27928$, $0.20134$, $0.40134$) |
| Faà di Bruno identity & $C^k$ decay | `verify.py` | Exact + Float64 | $s \in \{\tfrac{3}{2}, \tfrac{5}{2}\}$, $k = 0..6$, $\varepsilon \ge 10^{-12}$ |
| Asymmetric $\tau_n$ & $z = -1$ cutoff | `verify.py`, `stress.py` | Float64 (2 quadratures) | 10 configs ($n \le 10^5$), diff $6.31 \times 10^{-16}$ |
| Difference spanning $g = f_2^{d-1} - f_1^{d-1}$ | `stress.py` | Float64 | $I, I'$; $d \in \{\tfrac{5}{2}, \tfrac{7}{2}, \tfrac{9}{2}\}$, err $< 10^{-14}$ |
| Prop. 4 parity-flip signs, $\det A(x)$, $m = 2$ | `verify.py`, `stress.py` | Exact (`SymPy`, $\mathbb{Q}[x]$) | 24 (`det`) + 32 (Pascal $A^{(s)}$) + Borcherds signs |
| Adversarial mutations & `-O` refusal | `stress.py` | Exact + Float64 | 10 mutations rejected, 0 failures |

**Note on Checks 2B--2C vs. actual-VOSA Fock-space testing.** Checks 2B and 2C in `verify.py` are **algebraic consistency checks** (they verify the Borcherds binomial combination for $N = 1$ super-Virasoro and the exponent arithmetic passing from even zero-mode orders $w' - 1$ to odd order $d - 1$, rather than independently proving the analytic zero-mode bound). To test Proposition 5 directly on actual VOSAs without hard-coding energy exponents, `stress.py` (`Indep F`) builds the exact sparse Fock-space matrices of the odd primary $b = i\psi^1_{(-1)}\psi^2_{(-1)}\psi^3_{(-1)}\Omega$ ($d = \tfrac{3}{2}$) in $F^{\otimes 3}$ up to $h = 7$ ($\dim V_7 = 153$) and $b = \psi^1_{(-1)}\cdots\psi^5_{(-1)}\Omega$ ($d = \tfrac{5}{2}$) in $F^{\otimes 5}$ up to $h = 5$ ($\dim V_5 = 465$), checks the exact Hermitian adjoint $b_r^* = +b_{-r}$ and anticommutator positivity identity directly on the Fock-space matrices, and computes $\sup_{\xi \in V_h, \|\xi\|=1}\|b_r\xi\|^2$: for $d = \tfrac{3}{2}$, $\|b_{1/2}|_{V_h}\|^2 = 2h - 1$ identically for all $h \in \{2, \tfrac{5}{2}, \dots, 7\}$ (confirming sharpness of order $d - 1 = \tfrac{1}{2}$); for $d = \tfrac{5}{2}$, the maximum ratios $\|b_r|_{V_h}\|^2 / (1+h)^3$ across all $h \le 5$ are $0.27928 < 0.30$ ($r = \tfrac{1}{2}$), $0.20134 < 0.25$ ($r = \tfrac{3}{2}$), and $0.40134 < 0.45$ ($r = -\tfrac{1}{2}$), all logged directly in `logs/stress.log`.

**Independent recomputations, boundaries, and mutations (`verify/stress.py`).** In addition to six independent recomputations (Pascal row-elimination triangularization verifying the stage-by-stage formula $A^{(s)}(x)$ and Proposition 4's Borcherds sign/index identities for $Q = 1..8$ without calling `Matrix.det()`, 16-dimensional Jordan--Wigner CAR construction, composite $12 \times 128$-point Gauss--Legendre quadrature cross-checked against `scipy.integrate.quad`, explicit flat-bump difference spanning on both $I$ and $I'$, symbolic $m = 2$ Cauchy-kernel expansions plus Driessler--Fröhlich spectral domination, and the actual-VOSA Fock-space operator-norm test on $F^{\otimes 3}$ and $F^{\otimes 5}$) and 3 boundary checks (extended weights $d = \tfrac{1}{2}..\tfrac{21}{2}$, the $z = -1$ antiperiodicity obstruction, and the $d = \tfrac{3}{2}$ boundary of Case 3), `stress.py` asserts that 10 adversarial mutations fail for their intended reasons: (1) wrong real phase $+1$ at $d = \tfrac{1}{2}$ gives skew-adjoint $-b_{-r}$; (2) untwisted commutator $[A_1, A_2] \ne 0$; (3) wrong Klein sign $+i\Gamma A_2 \ne Z A_2 Z^*$; (4) polynomial zero $f(x) = x^4$ diverges as $15120/\sqrt{\varepsilon}$ at $k = 8$, $s = \tfrac{3}{2}$; (5) polynomial zero $f(x) = x^2$ diverges as $9/\sqrt{\varepsilon}$ at $k = 4$, $s = \tfrac{3}{2}$; (6) perturbing $A_{0,0} \mathrel{+}= x$ at $Q = 3, N' = 0$ yields a degree-$3$ non-unit determinant in $\mathbb{Q}[x]$; (7) shifting Miyamoto's row argument $h \mapsto 2h$ in $\binom{-x+h}{j}$ at $Q = 2, N' = 0$ breaks unimodularity ($\det = 2$); (8) shifted vacuum index $\Omega_{(-x)}\alpha$ fails $\delta_{0,x}$; (9) wrong bosonic sign in odd--odd Borcherds breaks $\{G_r, G_{-r}\}$; and (10) subprocess `python3 -O` invocation fails on both `verify.py` and `stress.py`.

**What the programs do and do not check.** The Python scripts verify finite-dimensional algebraic identities, actual-VOSA Fock-space norms up to finite energy cutoffs, symbolic expansions, quadrature containment, difference spanning, and boundary failures. They do **not** mechanically check the infinite-dimensional Hilbert-space or algebraic proofs of Theorem 1, Corollaries 2--3, or Propositions 4--6 (such as Driessler--Fröhlich, [CGH26, Theorem 6.4], or Miyamoto ODE uniqueness).

# 5. Scope and limits

- **Paper proofs, not formally verified or peer reviewed.** Theorem 1, Corollaries 2--3, and Propositions 4--6 are proved analytically on paper and are not formalized in Lean 4 or another proof assistant. This preprint has not been peer reviewed by human specialists in vertex operator superalgebras or algebraic quantum field theory.
- **Dependency on uncertified internal Lean 4 lemmas and an unrefereed preprint [OAI26].** For general non-rational $C_2$-cofinite VOSAs, Propositions 5--6 and Theorem 1 rely on three internal bosonic Lean 4 lemmas in OpenAI's unrefereed repository `openai/math` at commit `0a7d702ba` (\nolinkurl{ConformalNetContinuation.lean:76}, \nolinkurl{ModuleOptimalEnergy.lean:59}, and \nolinkurl{ModuleCurrentEnergy.lean:16}) whose $C_2$-only hypotheses are not stated in OpenAI's preprint [OAI26] and are not certified by \nolinkurl{ComparatorChallenges/VertexAlgebraNet.lean}; in particular, \nolinkurl{GradingRestrictedModule} and \nolinkurl{GradingRestrictedModule.UnitaryStructure} sit outside the comparator challenge file. We audited their definitions in Section 4.1 and verified them with `leanchecker` (`lean_audit/`), but did not re-prove \nolinkurl{optimal_quasiPrimary_energyBound} on paper. By contrast, when $V_{\bar 0}$ is strongly rational (Corollaries 2 and 3), the bosonic inputs appear directly in OpenAI's unrefereed preprint [OAI26, Theorems 1.1 and 3.1, Corollary 3.4].
- **Unread secondary sources.** Five classical references were not read directly in their original published form and are cited via primary sources read directly in their arXiv LaTeX sources: R. Longo [Lon03, Proposition 36] (cited via [Gau25, Section 2.2] and [CG25, Remark 4.4]); S. Carpi, Y. Kawahigashi, and R. Longo [CKL08, Section 2.6, Proposition 22, and Corollary 25] (cited via [Gau25, proofs of Proposition 3.8 and Corollary 3.11]); V. Toledano Laredo [Tol99, Proposition 2.1, Corollary 2.2, Theorem 5.2.1, and Proposition 5.2.4] (cited via [CGH26, Section 4.2 and proof of Theorem 7.15]); C. J. Fewster and S. Hollands [FH05, Theorem 4.1] (cited via [CTW22, Section 3]); and W. Driessler and J. Fröhlich [DF77] (cited via the self-contained proof in [CTW22, Theorem 3.4]). Journal pagination of [CGH26] and [Gau25] was verified via Crossref, while all cited theorem, proposition, lemma, corollary, conjecture, example, and remark numbers in [CGH26], [Gau25], [CG25], [CTW22], [HM24], [DNR21], [HT26], [Miy04], [Miy13], [Miy15], and [OAI26] were checked directly in their LaTeX sources (`arXiv:2304.14263v3`, `arXiv:2410.07099v2`, `arXiv:2506.04270v2`, `arXiv:2103.16475v5`, `arXiv:2303.17190v2`, `arXiv:2001.00365v1`, `arXiv:2612.14770v1`, `arXiv:math/0209101v2`, `arXiv:1305.3008v1`, `arXiv:1306.5031v1`, and `openai/math` commit `0a7d702ba`).
- **Cases not covered.**
  1. *Non-$C_2$-cofinite simple unitary VOSAs:* Conjecture 4.33 of [CGH26] remains open outside the $C_2$-cofinite class.
  2. *Hypothetical fake copies of $VB^\natural$ and $VB^\natural \hat\otimes F$:* As in [Gau25], Corollary 2 does not prove unitarity of hypothetical fake copies of $VB^\natural$ or $VB^\natural \hat\otimes F$; Theorem 1 shows that any unitary such VOSA is automatically strongly graded-local.
  3. *Superalgebra fixed-point regularity:* Although [HM24, Propositions 2.4 and 2.6] (via the orbifold regularity chain [DNR21, DRY22, Miy15, CM16] cited in the proof of [HM24, Proposition 2.4]) and [CG25, Remark 4.2] identify strong rationality of a simple CFT-type VOSA $V$ with strong rationality of $V_{\bar 0}$, we state Corollary 3 directly under strong rationality of $V_{\bar 0}$ and do not give a standalone proof of [CM16] in the superalgebra setting.
- **Floating-point sanity checks.** Checks 2A, 3 (numerical grid), and 4 of `verify.py` and independent checks B, C, D, and F (eigenvalue extraction from exact integer Fock-space matrices) of `stress.py` use IEEE-754 double-precision arithmetic and serve as numerical sanity and stress checks rather than parts of the analytic proof.
- **Prior-work search reproducibility.** Live online API queries in \nolinkurl{PRIOR_WORK_SWEEP_2026-12-13.md} were externally executed on 2026-12-13 and are not offline-reproducible from this archive.
- **Third-party code and licensing.** All text, verification scripts, and `lean_audit/` driver/logs in this archive are original (CC BY 4.0 for text and logs; MIT for Python scripts). No source code from `openai/math` is redistributed inside `verify/`.

# 6. AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

# References

- **[CG25]** S. Carpi and T. Gaudio, *Conformal nets from minimal $W$-algebras*, Commun. Math. Phys. **406** (2025), 300. doi:10.1007/s00220-025-05468-2; arXiv:2506.04270v2.
- **[CGH26]** S. Carpi, T. Gaudio, and R. Hillier, *From vertex operator superalgebras to graded-local conformal nets and back*, Rev. Math. Phys. **38** (2026), no. 8, 2550026. doi:10.1142/S0129055X25500266; arXiv:2304.14263v3.
- **[CKL08]** S. Carpi, Y. Kawahigashi, and R. Longo, *Structure and classification of superconformal nets*, Ann. Henri Poincaré **9** (2008), no. 6, 1069--1121. doi:10.1007/s00023-008-0381-9. (Cited via [Gau25].)
- **[CKLW18]** S. Carpi, Y. Kawahigashi, R. Longo, and M. Weiner, *From vertex operator algebras to conformal nets and back*, Mem. Amer. Math. Soc. **254** (2018), no. 1213, vi+85 pp. doi:10.1090/memo/1213; arXiv:1503.01260v4.
- **[CT23]** S. Carpi and L. Tomassini, *Energy bounds for vertex operator algebra extensions*, Lett. Math. Phys. **113** (2023), no. 3, art. 59. doi:10.1007/s11005-023-01682-y; arXiv:2303.14097v2.
- **[CTW22]** S. Carpi, Y. Tanimoto, and M. Weiner, *Local energy bounds and strong locality in chiral CFT*, Commun. Math. Phys. **390** (2022), no. 1, 169--192. doi:10.1007/s00220-021-04291-9. Corrected version used here: arXiv:2103.16475v5.
- **[CTW23]** S. Carpi, Y. Tanimoto, and M. Weiner, *Correction to: Local energy bounds and strong locality in chiral CFT*, Commun. Math. Phys. **402** (2023), no. 2, 2129--2130. doi:10.1007/s00220-023-04791-w.
- **[CM16]** S. Carnahan and M. Miyamoto, *Regularity of fixed-point vertex operator subalgebras*, arXiv:1603.05645v4 (2018).
- **[DF77]** W. Driessler and J. Fröhlich, *The reconstruction of local observable algebras from the Euclidean Green's functions of relativistic quantum field theory*, Ann. Inst. H. Poincaré Sect. A **27** (1977), 221--236. (Cited via [CTW22, Theorem 3.4].)
- **[DNR21]** C. Dong, S.-H. Ng, and L. Ren, *Vertex operator superalgebras and the 16-fold way*, Trans. Amer. Math. Soc. **374** (2021), 7779--7810. doi:10.1090/tran/8454; arXiv:2001.00365v1.
- **[DRY22]** C. Dong, L. Ren, and M. Yang, *Super orbifold theory*, Adv. Math. **405** (2022), 108481. doi:10.1016/j.aim.2022.108481; arXiv:2104.03533v2.
- **[FH05]** C. J. Fewster and S. Hollands, *Quantum energy inequalities in two-dimensional conformal field theory*, Rev. Math. Phys. **17** (2005), no. 5, 577--612. \nolinkurl{doi:10.1142/S0129055X05002406}. (Cited via [CTW22, Section 3].)
- **[Gau25]** T. Gaudio, *Unitarity and strong graded locality of holomorphic vertex operator superalgebras with central charge at most 24*, Ann. Henri Poincaré **26** (2025), 4575--4616. doi:10.1007/s00023-025-01542-6; arXiv:2410.07099v2.
- **[Gui26a]** B. Gui, *Unbounded field operators in categorical extensions of conformal nets*, Invent. Math. **244** (2026), 899--965. doi:10.1007/s00222-026-01407-7; arXiv:2001.03095v5.
- **[Gui26b]** B. Gui, *Comparison of extensions of unitary vertex operator algebras and conformal nets*, arXiv:2505.03235v3 (2026).
- **[HM24]** G. Höhn and S. Möller, *Classification of self-dual vertex operator superalgebras of central charge at most 24*, arXiv:2303.17190v2 (2024).
- **[HT26]** A. G. Henriques and J. E. Tener, *Integrable VOAs*, arXiv:2612.14770v1 (2026).
- **[Lon03]** R. Longo, *Conformal subnets and intermediate subfactors*, Commun. Math. Phys. **237** (2003), no. 1--2, 7--30. doi:10.1007/s00220-003-0814-8. (Cited via [Gau25, Section 2.2] and [CG25, Remark 4.4].)
- **[Miy04]** M. Miyamoto, *Modular invariance of vertex operator algebras satisfying $C_2$-cofiniteness*, Duke Math. J. **122** (2004), no. 1, 51--91. doi:10.1215/S0012-7094-04-12212-2; arXiv:math/0209101v2.
- **[Miy13]** M. Miyamoto, *$C_1$-cofiniteness and fusion products of vertex operator algebras*, arXiv:1305.3008v1 (2013).
- **[Miy15]** M. Miyamoto, *$C_2$-cofiniteness of cyclic-orbifold models*, Commun. Math. Phys. **335** (2015), no. 3, 1279--1286. doi:10.1007/s00220-014-2252-1; arXiv:1306.5031v1.
- **[OAI26]** OpenAI, *Strongly rational unitary vertex operator algebras and conformal nets*, unrefereed preprint dated September 25, 2026, GitHub repository `openai/math`, commit \nolinkurl{0a7d702ba75db81ba09de7600adeefcd637588c1}, \nolinkurl{https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Strongly-rational-unitary-vertex-operator-algebras-and-conformal-nets-September-25-2026/paper.pdf}.
- **[Tol99]** V. Toledano Laredo, *Integrating unitary representations of infinite-dimensional Lie groups*, J. Funct. Anal. **161** (1999), no. 2, 478--508. doi:10.1006/jfan.1998.3359. (Cited via [CGH26, Section 4.2 and proof of Theorem 7.15].)
