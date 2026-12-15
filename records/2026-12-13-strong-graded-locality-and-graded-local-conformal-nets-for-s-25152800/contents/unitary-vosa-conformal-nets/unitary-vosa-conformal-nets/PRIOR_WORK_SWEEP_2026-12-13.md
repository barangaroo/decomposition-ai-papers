# Prior-Work Search Log (2026-12-13): Unitary $C_2$-Cofinite VOSAs and Graded-Local Conformal Nets

- **Search Date:** 2026-12-13
- **Target Result:** Every simple, CFT-type, $C_2$-cofinite unitary vertex operator superalgebra (VOSA) $V = V_{\bar 0} \oplus V_{\bar 1}$ satisfies fermionic energy bounds of order $0$ ($d = 1/2$) and order $d - 1$ ($d \ge 3/2$), is strongly graded-local, and generates a unique (up to isomorphism) irreducible graded-local conformal net $\mathcal{A}_V$ on $S^1$ (answering Carpi--Gaudio--Hillier, `arXiv:2304.14263v3`, Conjecture 4.33 across the $C_2$-cofinite class without rationality or $N = 1$ superconformal hypotheses).
- **Primary Corollaries Audited:**
  1. Direct analytic proof of strong graded-locality and holomorphic graded-local conformal nets for all 59 remaining glueing-type-III nice holomorphic $c = 24$ unitary VOSAs with trivial weight-$1/2$ subspace left open in Gaudio (`arXiv:2410.07099v2`, Section 1, Theorem 3.10, and Remark 3.13 toward Conjecture 3.14), preserving Gaudio's caveat excluding hypothetical fake copies of $VB^\natural$ / $VB^\natural \hat\otimes F$ whose unitarity remains open (noting that $c < 24$ is already proved in Gaudio Corollary 3.11 and the 59 strongly rational $c = 24$ cases also follow from OpenAI Theorems 1.1 and 8.1 combined with Gaudio Lemma 2.39).
  2. Complete rationality of $\mathcal{A}_V$ when $V_{\bar 0}$ is strongly rational (equivalently $V$ is strongly rational by Höhn--Möller `arXiv:2303.17190v2` Propositions 2.4 and 2.6 and Carpi--Gaudio `arXiv:2506.04270v2` Remark 4.2), via OpenAI's September 25, 2026 Theorem 1.1(4) on $\mathcal{A}_{V_{\bar 0}}$, Carpi--Gaudio--Hillier Proposition 6.2, and Longo 2003 Proposition 36 (cited via Gaudio `arXiv:2410.07099v2`, Section 2.2 and Carpi--Gaudio `arXiv:2506.04270v2`, Remark 4.4).

---

## 1. Channels Searched and Execution Disclosure

Automated multi-database search was attempted first on 2026-12-13 (queries: `"strongly graded-local"`, `"vertex operator superalgebra conformal net"`, `"Carpi Gaudio Hillier"`, `"C2-cofinite unitary vertex operator algebra strong locality"`; citation sources: `1503.01260`, `2304.14263`, `2303.14097`, `2103.16475`), encountering TLS certificate verification errors under a local proxy. All channels were therefore executed directly on **2026-12-13** via standard-TLS API queries and web search (externally executed live queries; not offline-reproducible from this archive):

| Channel | Queries / Scope Executed (2026-12-13) | Result |
| :--- | :--- | :--- |
| **arXiv Export API** (`export.arxiv.org`) | `"strongly graded-local"`, `"graded-local conformal net"`, `"vertex operator superalgebra"`, author sweeps across Carpi, Gaudio, Hillier, Tanimoto, Weiner, Gui, Henriques, Tener, Miyamoto, Carnahan, McRae, Dong--Ng--Ren, Dong--Ren--Yang (through 2026-12-13) | No prior proof of strong graded-locality for general $C_2$-cofinite or general strongly rational unitary VOSAs |
| **OpenAlex API** (`api.openalex.org`) | Topic queries plus `cites:` citation sweeps for `arXiv:2304.14263` (CGH) and `arXiv:1503.01260` (CKLW); 2026 citer count = 0 for both | No prior proof found |
| **Zenodo REST API** (`zenodo.org/api/records`) | `"strongly graded-local"`, `"graded-local conformal net"`, `"vertex operator superalgebra conformal net"` | 0 matching records; nearest Dec 2026 records (`doi:10.5281/zenodo.24806549`, `doi:10.5281/zenodo.24803161`, `doi:10.5281/zenodo.23004310`) are unrelated |
| **Hexagon & Palomar** (`hexagonmath.org`) | Conformal nets / holomorphic VOA and VOSA postings through Dec 2026 (`hexagon:2612.00450v1`, `hexagon:2611.00034v1`) | Bosonic conformal nets only ($c \equiv 0 \pmod 8$, Haagerup $E_8$); no VOSA strong graded-locality results |
| **GitHub & AI-math archives** | Direct verbatim inspection of all 779 preprints and all 143 `.lean` files in `OAI/RepresentationTheory/VertexAlgebra/` of `openai/math` (commit `0a7d702ba75db81ba09de7600adeefcd637588c1`); web/API inspection of `mathcommunity/oai-math-revised`, `acprk/openai-math-remarks`, `AlecKriebel/Math`, `Foundation-0/f0`, `Argus-AiTeam/argus-mathematics`, `google-deepmind/formal-conjectures` | Bosonic $C_2$-cofinite VOA strong locality and module energy bounds exist as internal Lean 4 lemmas in `openai/math` (outside the strongly rational paper statements and comparator file; cited and audited in `lean_audit/`, not claimed); 0 VOSA or graded-local conformal net results |

---

## 2. External Upstream Input Audited (Not Claimed)

- **OpenAI (September 25, 2026)**, *"Strongly rational unitary vertex operator algebras and conformal nets"* (GitHub repository `openai/math`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`; Lean library `OAI/RepresentationTheory/VertexAlgebra/`, 143 `.lean` files):
  - **Published preprint and comparator scope:** Theorems 1.1, 3.1, and 8.1, Corollary 3.4, `lean/docs/280.md`, and `ComparatorChallenges/VertexAlgebraNet.lean` (`main`) all assume a **strongly rational** bosonic VOA (`IsStronglyRational`).
  - **Uncertified internal Lean 4 lemmas imported for the non-rational $C_2$-cofinite case:**
    - `ConformalNetContinuation.lean:76` (`cklwStrongLocal_and_conformalNet`): proves CKLW strong locality and irreducible conformal net construction for a CFT-type unitary bosonic VOA using solely `hc : A.toVertexAlgebra.C2Cofinite`.
    - `ModuleOptimalEnergy.lean:59` (`optimal_quasiPrimary_energyBound`) and `ModuleCurrentEnergy.lean:16` (`current_linear_energyBound`): establish optimal module energy bounds for a $C_2$-cofinite CFT-type unitary bosonic VOA acting on any unitary `GradingRestrictedModule` (`ModuleEnergyModel.lean:12-67`, sitting outside `VertexAlgebraNet.lean`; `ModuleBands.lean:10` accommodates bands `t in [0, 1)`, hence $V_{\bar 1}$ at $\tau = 1/2$).
  - **Independent kernel audit:** `lean_audit/` preserves our Lean `v4.34.1` `#print axioms` (`[propext, Classical.choice, Quot.sound]` only) and `leanchecker` (exit 0, `111.40 s`) verification plus definition-by-definition faithfulness table.
  - **Scope limit:** exclusively bosonic; contains 0 theorems on VOSAs, half-integer conformal weights, Klein twists, or graded-local conformal nets.

---

## 3. Direct Prior Art Reviewed

1. **S. Carpi, T. Gaudio, and R. Hillier**, *From vertex operator superalgebras to graded-local conformal nets and back*, Rev. Math. Phys. **38** (2026), no. 8, 2550026, `doi:10.1142/S0129055X25500266`, `arXiv:2304.14263v3`: establishes the VOSA to graded-local conformal net framework, states Conjecture 4.33 (still open in v3), proves Theorems 4.28, 4.29, 6.4, 6.8, and 7.15 (requiring both energy-boundedness and an $N = 1$ superconformal vector).
2. **T. Gaudio**, *Unitarity and strong graded locality of holomorphic vertex operator superalgebras with central charge at most 24*, Ann. Henri Poincaré **26** (2025), 4575--4616, `doi:10.1007/s00023-025-01542-6`, `arXiv:2410.07099v2`: proves unitarity for $c = 24$ (Proposition 3.5 and Theorem 3.6) and $c < 24$ (Corollary 3.7, modulo hypothetical fake copies of $VB^\natural$ / $VB^\natural \hat\otimes F$), strong graded-locality for $c < 24$ (Corollary 3.11) and 910 of 969 classified $c = 24$ nice holomorphic VOSAs (Section 1 and Theorem 3.10), leaving the 59 glueing-type-III cases with $V_{1/2} = 0$ open (Remark 3.13) and stating Conjecture 3.14 for all nice holomorphic VOSAs with $c \le 24$.
3. **S. Carpi and T. Gaudio**, *Conformal nets from minimal $W$-algebras*, Commun. Math. Phys. **406** (2025), 300, `doi:10.1007/s00220-025-05468-2`, `arXiv:2506.04270v2`: unitary minimal $W$-algebras; Remark 4.2 states that a simple CFT-type VOSA $V$ is strongly rational iff $V_{\bar 0}$ is; Remark 4.4 recalls Longo Proposition 36.
4. **S. Carpi, Y. Tanimoto, and M. Weiner**, *Local energy bounds and strong locality in chiral CFT*, Commun. Math. Phys. **390** (2022), 169--192 (`doi:10.1007/s00220-021-04291-9`) and Correction, Commun. Math. Phys. **402** (2023), 2129--2130 (`doi:10.1007/s00220-023-04791-w`), `arXiv:2103.16475v5`: bosonic global-to-local and Driessler--Fröhlich criteria (Proposition 3.2, Theorems 3.4--3.5, Lemma 3.6, Theorem 3.7, Remark 3.9).
5. **S. Carpi and L. Tomassini**, *Energy bounds for vertex operator algebra extensions*, Lett. Math. Phys. **113** (2023), art. 59, `doi:10.1007/s11005-023-01682-y`, `arXiv:2303.14097v2`: bosonic VOA extensions only.
6. **B. Gui**, *Unbounded field operators in categorical extensions of conformal nets*, Invent. Math. **244** (2026), 899--965, `doi:10.1007/s00222-026-01407-7`, `arXiv:2001.03095v5`, and *Comparison of extensions of unitary vertex operator algebras and conformal nets*, `arXiv:2505.03235v3`: strongly rational bosonic VOA extensions under complete unitarity and strong braiding.
7. **A. G. Henriques and J. E. Tener**, *Integrable VOAs*, `arXiv:2612.14770v1`: bosonic unitary VOAs only (verified directly in `integrable.tex`).
8. **M. Miyamoto**, `arXiv:math/0209101v2` (*Duke Math. J.* **122**, 2004, `doi:10.1215/S0012-7094-04-12212-2`), `arXiv:1305.3008v1`, and `arXiv:1306.5031v1` (*Commun. Math. Phys.* **335**, 2015, `doi:10.1007/s00220-014-2252-1`): bosonic $C_2$-cofiniteness orbifold and intertwining-operator methods (`1305.3008v1` Lemma 3 omits the $m = 2$ writeup).
9. **S. Carnahan and M. Miyamoto**, `arXiv:1603.05645v4` (bosonic fixed-point regularity); **G. Höhn and S. Möller**, `arXiv:2303.17190v2` (Propositions 2.4 and 2.6 relate strong rationality of $V$ and $V_{\bar 0}$; Theorem 8.3 and Remark 8.4 classify the 968 $c = 24$ nice holomorphic VOSAs plus $VB^\natural \hat\otimes F$, totaled as 969 in Gaudio Section 1); **C. Dong, S.-H. Ng, and L. Ren**, `arXiv:2001.00365v1` (Section 4 remarks regularity of $V$ iff regularity of $V_{\bar 0}$ via Miyamoto and Carnahan--Miyamoto); **C. Dong, L. Ren, and M. Yang**, `arXiv:2104.03533v2`.
10. **R. Longo**, *Conformal subnets and intermediate subfactors*, Commun. Math. Phys. **237** (2003), 7--30, `doi:10.1007/s00220-003-0814-8`, Proposition 36 (not read directly; cited via Gaudio `arXiv:2410.07099v2`, Section 2.2 and Carpi--Gaudio `arXiv:2506.04270v2`, Remark 4.4).

---

## 4. Unrelated Dec 2026 Zenodo / Hexagon Hits Inspected and Ruled Out

- `doi:10.5281/zenodo.24806549` (2026-12-04): subquotient-generation obstruction in tricritical Ising $c = 7/10$; unrelated.
- `doi:10.5281/zenodo.24803161` (Dec 2026): level-one $\mathfrak{psl}_{n|n}$; unrelated.
- `doi:10.5281/zenodo.23004310` (Sept 2026): 2D free boson conformal nets; unrelated.
- `hexagon:2612.00450v1` (holomorphic bosonic conformal nets, $c \equiv 0 \pmod 8$) and `hexagon:2611.00034v1` (Haagerup symmetries of $E_8$, $c = 8$): bosonic only.

---

## 5. Priority Statement

We found no earlier proof of strong graded-locality for all simple CFT-type $C_2$-cofinite unitary VOSAs, or an earlier direct analytic proof of strong graded-locality for the 59 glueing-type-III nice holomorphic $c = 24$ VOSAs with trivial weight-$1/2$ subspace (searched arXiv, OpenAlex, Zenodo, Hexagon Math, Palomar, GitHub, and the web on 2026-12-13); this is not a claim of priority.
